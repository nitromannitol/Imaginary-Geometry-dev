import IGBlueprint.Lib.N76_4Loop

/-! Node 76.4: the loop through a bead has two sides, the beads before and the beads after.

The seam relation never joins a clock value below `u0` to one above it, so the two halves of the
seam do not touch each other. A connected neighbourhood of a seam point which meets a disc and
misses its boundary curve cannot exist, so each side together with the loop is closed. No Jordan
curve theorem and no property of the lengths beyond finiteness is used. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Rigid

section Masses

variable {γ : ℝ} {D : BeadSequence}

private lemma side_lt_top (hd : WedgeData γ D) (n : ℕ) (s : Side) :
    sideMass γ D s (Ioo 0 (D n).1) < ⊤ := hd.finite _ (hd.pos n) s

private lemma len_lt_top (hd : WedgeData γ D) (n : ℕ) (s : Side) :
    (D n).2.length γ s univ < ⊤ := by
  have h : (D n).2.length γ s univ ≤ sideMass γ D s (Ioo 0 ((D n).1+1)) := by
    unfold sideMass
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [if_pos (show (D n).1 ∈ Ioo 0 ((D n).1+1) from ⟨hd.pos n, lt_add_one _⟩)]
  exact h.trans_lt (hd.finite _ (by have := hd.pos n; linarith) s)

private lemma side_add (k : ℕ) (s : Side) (A : Set ℝ) :
    ∑' j, ((if (D j).1 ∈ A then (D j).2.length γ s univ else 0) +
        (if j = k then (D k).2.length γ s univ else 0))
      = sideMass γ D s A + (D k).2.length γ s univ := by
  rw [ENNReal.tsum_add, tsum_ite_eq]
  rfl

private lemma side_Ioc (hd : WedgeData γ D) (k : ℕ) (s : Side) :
    sideMass γ D s (Ioc 0 (D k).1) =
      sideMass γ D s (Ioo 0 (D k).1) + (D k).2.length γ s univ := by
  rw [← side_add]
  unfold sideMass
  refine tsum_congr fun j => ?_
  by_cases hj : j = k
  · rw [hj, if_pos (show (D k).1 ∈ Ioc 0 (D k).1 from ⟨hd.pos k, le_rfl⟩),
      if_neg (show (D k).1 ∉ Ioo 0 (D k).1 from fun h => lt_irrefl _ h.2), if_pos rfl, zero_add]
  · rw [if_neg hj, add_zero]
    by_cases h1 : (D j).1 ∈ Ioo 0 (D k).1
    · rw [if_pos h1, if_pos (show (D j).1 ∈ Ioc 0 (D k).1 from ⟨h1.1, h1.2.le⟩)]
    · rw [if_neg h1, if_neg (show (D j).1 ∉ Ioc 0 (D k).1 from
        fun h => h1 ⟨h.1, lt_of_le_of_ne h.2 fun e => hj (hd.times e)⟩)]

private lemma before_le (hd : WedgeData γ D) {k n : ℕ} (h : (D k).1 < (D n).1) (s : Side) :
    sideMass γ D s (Ioo 0 (D k).1) + (D k).2.length γ s univ ≤ sideMass γ D s (Ioo 0 (D n).1) := by
  rw [← side_add]
  unfold sideMass
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : j = k
  · rw [hj, if_neg (show (D k).1 ∉ Ioo 0 (D k).1 from fun h => lt_irrefl _ h.2), if_pos rfl,
      if_pos (show (D k).1 ∈ Ioo 0 (D n).1 from ⟨hd.pos k, h⟩), zero_add]
  · rw [if_neg hj, add_zero]
    by_cases hj' : (D j).1 ∈ Ioo 0 (D k).1
    · rw [if_pos hj', if_pos (show (D j).1 ∈ Ioo 0 (D n).1 from ⟨hj'.1, hj'.2.trans h⟩)]
    · rw [if_neg hj']
      exact zero_le

private lemma massOn_eq (hd : WedgeData γ D) (n : ℕ) (s : Side) (x : ℝ) :
    massOn γ D (Ioi 0) n s x =
      sideMass γ D s (Ioo 0 (D n).1) + (D n).2.length γ s {y | sgn s y ≤ x} := by
  have h : ∀ k, (if (D k).1 ∈ Ioi (0:ℝ) then (D k).2.length γ s
        (if k = n then {y | sgn s y ≤ x} else if (D k).1 < (D n).1 then univ else ∅) else 0)
      = (if (D k).1 ∈ Ioo 0 (D n).1 then (D k).2.length γ s univ else 0) +
        (if k = n then (D n).2.length γ s {y | sgn s y ≤ x} else 0) := by
    intro k
    rw [if_pos (show (D k).1 ∈ Ioi (0:ℝ) from hd.pos k)]
    by_cases hk : k = n
    · rw [hk, if_pos rfl, if_pos rfl,
        if_neg (show (D n).1 ∉ Ioo 0 (D n).1 from fun h => lt_irrefl _ h.2), zero_add]
    · rw [if_neg hk, if_neg hk, add_zero]
      by_cases hlt : (D k).1 < (D n).1
      · rw [if_pos hlt, if_pos (show (D k).1 ∈ Ioo 0 (D n).1 from ⟨hd.pos k, hlt⟩)]
      · rw [if_neg hlt, if_neg (show (D k).1 ∉ Ioo 0 (D n).1 from fun h => hlt h.2), measure_empty]
  unfold massOn sideMass
  refine (tsum_congr h).trans ?_
  rw [ENNReal.tsum_add, tsum_ite_eq]
  congr 1
  exact tsum_congr fun k => by split_ifs <;> rfl

private lemma massOn_toReal (hd : WedgeData γ D) (n : ℕ) (s : Side) (x : ℝ) :
    (massOn γ D (Ioi 0) n s x).toReal = (sideMass γ D s (Ioo 0 (D n).1)).toReal +
      ((D n).2.length γ s {y | sgn s y ≤ x}).toReal := by
  rw [massOn_eq hd, ENNReal.toReal_add (side_lt_top hd n s).ne
    ((measure_mono (subset_univ _)).trans_lt (len_lt_top hd n s)).ne]

private lemma massOn_mono (hd : WedgeData γ D) (n : ℕ) (s : Side) {x y : ℝ} (h : x ≤ y) :
    (massOn γ D (Ioi 0) n s x).toReal ≤ (massOn γ D (Ioi 0) n s y).toReal := by
  rw [massOn_toReal hd, massOn_toReal hd]
  refine add_le_add le_rfl (ENNReal.toReal_mono
    ((measure_mono (subset_univ _)).trans_lt (len_lt_top hd n s)).ne (measure_mono ?_))
  exact fun z (hz : sgn s z ≤ x) => show sgn s z ≤ y from hz.trans h

private lemma before_real (hd : WedgeData γ D) {k n : ℕ} (h : (D k).1 < (D n).1) (s : Side) :
    (sideMass γ D s (Ioo 0 (D k).1)).toReal + ((D k).2.length γ s univ).toReal ≤
      (sideMass γ D s (Ioo 0 (D n).1)).toReal := by
  rw [← ENNReal.toReal_add (side_lt_top hd k s).ne (len_lt_top hd k s).ne]
  exact ENNReal.toReal_mono (side_lt_top hd n s).ne (before_le hd h s)

/-- No identification of the seam crosses a clock value which lies inside both shore intervals. -/
private lemma seam_inv (hd : WedgeData γ D) (n : ℕ) (u0 : ℝ) (hu : u0 ∈ span γ D n) {x y : ℝ}
    (h : Relation.EqvGen (seamRelation γ D (Ioi 0)) x y) :
    (x < u0 ↔ y < u0) ∧ (x ≤ u0 ↔ y ≤ u0) := by
  induction h with
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  | rel x y hxy =>
    set A : Side → ℕ → ℝ := fun s k => (sideMass γ D s (Ioo 0 (D k).1)).toReal with hA
    set l : Side → ℕ → ℝ := fun s k => ((D k).2.length γ s univ).toReal with hl
    have hl0 : ∀ s k, 0 ≤ l s k := fun s k => ENNReal.toReal_nonneg
    set p := max (A .left n) (A .right n) with hp
    set q := min (A .left n + l .left n) (A .right n + l .right n) with hq
    have hAp : ∀ s, A s n ≤ p := fun s => by
      cases s
      exacts [le_max_left _ _, le_max_right _ _]
    have hqA : ∀ s, q ≤ A s n + l s n := fun s => by
      cases s
      exacts [min_le_left _ _, min_le_right _ _]
    have hpu : p < u0 := max_lt (hu .left).1 (hu .right).1
    have huq : u0 < q := lt_min (hu .left).2 (hu .right).2
    have hM : ∀ s k, (sideMass γ D s (Ioc 0 (D k).1)).toReal = A s k + l s k := fun s k => by
      rw [side_Ioc hd, ENNReal.toReal_add (side_lt_top hd k s).ne (len_lt_top hd k s).ne]
    have hlt : ∀ s k j, (D k).1 < (D j).1 → A s k + l s k ≤ A s j :=
      fun s k j h => before_real hd h s
    have key : (x, y) ∈ {z : ℝ × ℝ | (z.1 ≤ p ∧ z.2 ≤ p) ∨ (q ≤ z.1 ∧ q ≤ z.2)} := by
      refine closure_minimal ?_ ?_ hxy
      · rintro z ⟨k, -, hz | hz⟩
        · have e1 : z.1 = A .left k := by rw [hz]; rfl
          have e2 : z.2 = A .right k := by rw [hz]; rfl
          show (z.1 ≤ p ∧ z.2 ≤ p) ∨ (q ≤ z.1 ∧ q ≤ z.2)
          rw [e1, e2]
          rcases lt_trichotomy (D k).1 (D n).1 with h | h | h
          · exact Or.inl ⟨by linarith [hlt .left k n h, hl0 .left k, hAp .left],
              by linarith [hlt .right k n h, hl0 .right k, hAp .right]⟩
          · rw [hd.times h]
            exact Or.inl ⟨hAp .left, hAp .right⟩
          · exact Or.inr ⟨(hqA .left).trans (hlt .left n k h),
              (hqA .right).trans (hlt .right n k h)⟩
        · have e1 : z.1 = A .left k + l .left k := by rw [hz, ← hM]; rfl
          have e2 : z.2 = A .right k + l .right k := by rw [hz, ← hM]; rfl
          show (z.1 ≤ p ∧ z.2 ≤ p) ∨ (q ≤ z.1 ∧ q ≤ z.2)
          rw [e1, e2]
          rcases lt_trichotomy (D k).1 (D n).1 with h | h | h
          · exact Or.inl ⟨(hlt .left k n h).trans (hAp .left), (hlt .right k n h).trans (hAp .right)⟩
          · rw [hd.times h]
            exact Or.inr ⟨hqA .left, hqA .right⟩
          · exact Or.inr ⟨by linarith [hlt .left n k h, hl0 .left k, hqA .left],
              by linarith [hlt .right n k h, hl0 .right k, hqA .right]⟩
      · exact ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_le continuous_snd continuous_const)).union
          ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_le continuous_const continuous_snd))
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : x < u0 := lt_of_le_of_lt h1 hpu
      have h2' : y < u0 := lt_of_le_of_lt h2 hpu
      exact ⟨iff_of_true h1' h2', iff_of_true h1'.le h2'.le⟩
    · have h1' : u0 < x := lt_of_lt_of_le huq h1
      have h2' : u0 < y := lt_of_lt_of_le huq h2
      exact ⟨iff_of_false h1'.le.not_gt h2'.le.not_gt, iff_of_false h1'.not_ge h2'.not_ge⟩

end Masses

section Discs

variable {α : unitInterval → Sph} {J : Set ℕ} {G : ℕ → Sph → Sph}

private lemma mem_of_lim (P : Pearls α J G) {k : ℕ} (hk : k ∈ J) {F : Set Sph} (hF : IsClosed F)
    {l : Filter ℝ} [l.NeBot] {w : ℝ → Sph} {z : Sph} (hw : Tendsto w l (𝓝 z))
    (hz : z ∈ closure half) (hm : ∀ᶠ t in l, w t ∈ closure half ∧ G k (w t) ∈ F) : G k z ∈ F := by
  have h1 : Tendsto w l (𝓝[closure half] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hw, hm.mono fun _ h => h.1⟩
  exact hF.mem_of_tendsto ((P.cont k hk z hz).tendsto.comp h1) (hm.mono fun _ h => h.2)

private lemma edge_mem (s : Side) (t : ℝ) : pt ((edge s t : ℝ) : ℂ) ∈ closure half :=
  pt_closure_half (by simp)

private lemma edge_right (t : ℝ) : edge .right t = Real.exp t := by
  simp [edge, sgn]

private lemma edge_left (t : ℝ) : edge .left t = -Real.exp t := by
  simp [edge, sgn]

private lemma tendsto_zero_edge :
    Tendsto (fun t => pt ((edge .right t : ℝ) : ℂ)) atBot (𝓝 (pt 0)) := by
  refine (pt_continuous.tendsto _).comp ?_
  simp only [edge_right]
  exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp Real.tendsto_exp_atBot

private lemma tendsto_pole_edge :
    Tendsto (fun t => pt ((edge .right t : ℝ) : ℂ)) atTop (𝓝 pole) := by
  have h : Tendsto (fun t => ((edge .right t : ℝ) : ℂ)) atTop (cocompact ℂ) := by
    simp only [edge_right]
    exact (Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).comp
      (Real.tendsto_exp_atTop.mono_right atTop_le_cocompact)
  rw [← coclosedCompact_eq_cocompact] at h
  exact OnePoint.tendsto_coe_infty.comp h

private lemma zero_mem : pt 0 ∈ closure half := pt_closure_half (by simp)

/-- All boundary points of a disc lie where its two shores do. -/
private lemma bdry_in (P : Pearls α J G) {k : ℕ} (hk : k ∈ J) {F : Set Sph} (hF : IsClosed F)
    (h : ∀ s t, G k (pt ((edge s t : ℝ) : ℂ)) ∈ F) :
    ∀ q ∈ closure half, q ∉ half → G k q ∈ F := by
  intro q hq hqh
  rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
  · exact mem_of_lim P hk hF tendsto_pole_edge pole_closure_half
      (Eventually.of_forall fun t => ⟨edge_mem _ _, h _ _⟩)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have e : x = edge .left (Real.log (-x)) := by
      rw [edge_left, Real.exp_log (neg_pos.2 hx), neg_neg]
    rw [e]
    exact h _ _
  · rw [Complex.ofReal_zero]
    exact mem_of_lim P hk hF tendsto_zero_edge zero_mem
      (Eventually.of_forall fun t => ⟨edge_mem _ _, h _ _⟩)
  · have e : x = edge .right (Real.log x) := by rw [edge_right, Real.exp_log hx]
    rw [e]
    exact h _ _

private lemma disc_union_closed (P : Pearls α J G) {K : Set ℕ} (hK : K ⊆ J) {C : Set Sph}
    (hC : IsClosed C) (hb : ∀ k ∈ K, ∀ q ∈ closure half, q ∉ half → G k q ∈ C) :
    IsClosed ((⋃ k ∈ K, G k '' half) ∪ C) := by
  refine isClosed_of_closure_subset ?_
  rw [closure_union, hC.closure_eq]
  refine union_subset (fun z hz => ?_) subset_union_right
  by_cases hzα : z ∈ range α
  · refine Or.inr (by_contra fun hzC => ?_)
    have hzC' : z ∈ Cᶜ := hzC
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hz (connectedComponentIn Cᶜ z)
      hC.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hzC')
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hyU
    have hzk : z ∈ G k '' closure half := by
      by_contra hcon
      obtain ⟨q, hq, hqh, hqV⟩ := near_bdry P isPreconnected_connectedComponentIn (hK hk)
        ⟨y, hyV, hyk⟩ ⟨z, mem_connectedComponentIn hzC', hcon⟩
      exact connectedComponentIn_subset _ _ hqV (hb k hk q hq hqh)
    obtain ⟨q, hq, hqz⟩ := hzk
    by_cases hqh : q ∈ half
    · exact P.off k (hK hk) q hqh (hqz ▸ hzα)
    · exact hzC (hqz ▸ hb k hk q hq hqh)
  · obtain ⟨m, hm, hzm⟩ := P.cov z hzα
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hz _ (P.opn m hm) hzm
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy2
    have e : m = k := P.dis m hm k (hK hk) ⟨y, hy1, hyk⟩
    exact Or.inl (mem_biUnion (e ▸ hk) hzm)

end Discs

section Polar

private def par (c : ℝ) (p : ℝ × ℝ) : ℂ := (c:ℂ) + (p.1:ℂ) * Complex.exp ((p.2:ℂ) * Complex.I)

private lemma par_cont (c : ℝ) : Continuous (par c) := by
  unfold par
  fun_prop

private lemma par_im (c : ℝ) (p : ℝ × ℝ) : (par c p).im = p.1 * Real.sin p.2 := by
  simp [par, Complex.exp_ofReal_mul_I_im]

private lemma par_norm (c : ℝ) (p : ℝ × ℝ) : ‖par c p - c‖ = |p.1| := by
  simp [par, Complex.norm_exp_ofReal_mul_I]

private lemma par_zero (c ρ : ℝ) : par c (ρ, 0) = ((c+ρ : ℝ) : ℂ) := by
  simp [par]

private lemma par_pi (c ρ : ℝ) : par c (ρ, π) = ((c-ρ : ℝ) : ℂ) := by
  simp [par, Complex.exp_pi_mul_I, sub_eq_add_neg]

private lemma polar (c : ℝ) {q : ℂ} (hq : 0 < q.im) :
    ∃ θ ∈ Ioo 0 π, q = par c (‖q - c‖, θ) := by
  have him : (q - c).im = q.im := by simp
  refine ⟨(q - c).arg, ⟨?_, ?_⟩, ?_⟩
  · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by rw [him]; exact hq.le)) fun h => ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    rw [him] at this
    linarith
  · exact Complex.arg_lt_pi_iff.2 (Or.inr (by rw [him]; exact hq.ne'))
  · unfold par
    rw [Complex.norm_mul_exp_arg_mul_I]
    ring

private lemma polar_pos (c : ℝ) {q : ℂ} (hq : 0 < q.im) : 0 < ‖q - c‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have : (q - c).im = q.im := by simp
  rw [h] at this
  simp at this
  linarith

private lemma region_eq (c : ℝ) {R : Set ℝ} (hR : R ⊆ Ioi 0) :
    par c '' (R ×ˢ Ioo 0 π) = {q : ℂ | 0 < q.im ∧ ‖q - c‖ ∈ R} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    have h0 : (0:ℝ) < p.1 := hR h1
    refine ⟨?_, ?_⟩
    · rw [par_im]
      exact mul_pos h0 (Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2)
    · rw [par_norm, abs_of_pos h0]
      exact h1
  · rintro ⟨h1, h2⟩
    obtain ⟨θ, hθ, e⟩ := polar c h1
    exact ⟨(‖q - c‖, θ), ⟨h2, hθ⟩, e.symm⟩

private lemma region_closure (c : ℝ) {R : Set ℝ} (hR : R ⊆ Ioi 0) {ρ θ : ℝ} (hρ : ρ ∈ closure R)
    (hθ : θ ∈ Icc 0 π) : par c (ρ, θ) ∈ closure {q : ℂ | 0 < q.im ∧ ‖q - c‖ ∈ R} := by
  rw [← region_eq c hR]
  refine image_closure_subset_closure_image (par_cont c) ⟨(ρ, θ), ?_, rfl⟩
  rw [closure_prod_eq, closure_Ioo Real.pi_ne_zero.symm]
  exact ⟨hρ, hθ⟩

end Polar

private lemma Iio_preconnected (v0 : unitInterval) : IsPreconnected (Iio v0) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have e : (Subtype.val '' Iio v0 : Set ℝ) = Ico 0 (v0:ℝ) := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2.1, hv⟩
    · intro ht
      exact ⟨⟨t, ht.1, ht.2.le.trans v0.2.2⟩, ht.2, rfl⟩
  rw [e]
  exact isPreconnected_Ico

private lemma Ioi_preconnected (v0 : unitInterval) : IsPreconnected (Ioi v0) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have e : (Subtype.val '' Ioi v0 : Set ℝ) = Ioc (v0:ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, v.2.2⟩
    · intro ht
      exact ⟨⟨t, v0.2.1.trans ht.1.le, ht.2⟩, ht.1, rfl⟩
  rw [e]
  exact isPreconnected_Ioc

theorem loop_sides (γ : ℝ) (D : BeadSequence) (hd : WedgeData γ D) (α : unitInterval → Sph)
    (c : ℝ → ℝ) (G : ℕ → Sph → Sph) (h : WedgeChart γ D α c G) (n : ℕ) (u0 : ℝ)
    (hu : u0 ∈ span γ D n) (x : Side → ℝ)
    (hx : ∀ s, massOn γ D (Ioi 0) n s (x s) = ENNReal.ofReal u0)
    (v0 : unitInterval) (hv0 : v0 < 1) (hc : c v0 = u0) :
    (∀ s, G n (pt (edge s (x s))) = α v0) ∧
    LoopSides (loopSet α G n v0 (edge .left (x .left)) (edge .right (x .right)))
      (startSide D α G n v0 (edge .left (x .left)) (edge .right (x .right)))
      (endSide D α G n v0 (edge .left (x .left)) (edge .right (x .right))) := by
  have P := h.pearls
  have hJ : ∀ k, k ∈ {k | 0 < (D k).1} := hd.pos
  have hu0 : 0 ≤ u0 := ENNReal.toReal_nonneg.trans (hu .left).1.le
  have hxu : ∀ s, (massOn γ D (Ioi 0) n s (x s)).toReal = u0 := fun s => by
    rw [hx s, ENNReal.toReal_ofReal hu0]
  have hmem : ∀ v : unitInterval, v < 1 → (v:ℝ) ∈ Ico (0:ℝ) 1 := fun v hv => ⟨v.2.1, hv⟩
  have h0mem := hmem v0 hv0
  have clt : ∀ v : unitInterval, v < 1 → (c v < u0 ↔ v < v0) := fun v hv => by
    rw [← hc]
    exact h.clock_mono.lt_iff_lt (hmem v hv) h0mem
  have cle : ∀ v : unitInterval, v < 1 → (c v ≤ u0 ↔ v ≤ v0) := fun v hv => by
    rw [← hc]
    exact h.clock_mono.le_iff_le (hmem v hv) h0mem
  have cge : ∀ v : unitInterval, v < 1 → (u0 ≤ c v ↔ v0 ≤ v) := fun v hv => by
    rw [← hc]
    exact h.clock_mono.le_iff_le h0mem (hmem v hv)
  have cgt : ∀ v : unitInterval, v < 1 → (u0 < c v ↔ v0 < v) := fun v hv => by
    rw [← hc]
    exact h.clock_mono.lt_iff_lt h0mem (hmem v hv)
  have hpt : ∀ s, G n (pt (edge s (x s))) = α v0 := fun s => by
    obtain ⟨v, hv, e, hcv⟩ := h.bdry n s (x s)
    rw [hxu s] at hcv
    have : v = v0 := le_antisymm ((cle v hv).1 hcv.le) ((cge v hv).1 hcv.ge)
    rw [e, this]
  refine ⟨hpt, ?_⟩
  have hv00 : (0 : unitInterval) < v0 := by
    refine (clt 0 (lt_of_le_of_lt v0.2.1 hv0)).1 ?_
    show c ((0 : unitInterval) : ℝ) < u0
    rw [Set.Icc.coe_zero, h.clock_zero]
    exact ENNReal.toReal_nonneg.trans_lt (hu .left).1
  have hCIic : IsClosed (α '' Iic v0) := (isClosed_Iic.isCompact.image P.curve).isClosed
  have hCIci : IsClosed (α '' Ici v0) := (isClosed_Ici.isCompact.image P.curve).isClosed
  -- the two shores of the other beads
  have hbefore : ∀ k, (D k).1 < (D n).1 → ∀ s t, ∃ v, v < v0 ∧ G k (pt (edge s t)) = α v := by
    intro k hk s t
    obtain ⟨v, hv, e, hcv⟩ := h.bdry k s t
    refine ⟨v, (clt v hv).1 ?_, e⟩
    rw [hcv, massOn_toReal hd]
    have h1 := before_real hd hk s
    have h2 : ((D k).2.length γ s {y | sgn s y ≤ t}).toReal ≤ ((D k).2.length γ s univ).toReal :=
      ENNReal.toReal_mono (len_lt_top hd k s).ne (measure_mono (subset_univ _))
    linarith [(hu s).1]
  have hafter : ∀ k, (D n).1 < (D k).1 → ∀ s t, ∃ v, v0 < v ∧ v < 1 ∧
      G k (pt (edge s t)) = α v := by
    intro k hk s t
    obtain ⟨v, hv, e, hcv⟩ := h.bdry k s t
    refine ⟨v, (cgt v hv).1 ?_, hv, e⟩
    rw [hcv, massOn_toReal hd]
    have h1 := before_real hd hk s
    have h2 : (0:ℝ) ≤ ((D k).2.length γ s {y | sgn s y ≤ t}).toReal := ENNReal.toReal_nonneg
    linarith [(hu s).2]
  have hlo : ∀ s t, t ≤ x s → G n (pt (edge s t)) ∈ α '' Iic v0 := by
    intro s t ht
    obtain ⟨v, hv, e, hcv⟩ := h.bdry n s t
    exact ⟨v, (cle v hv).1 (by rw [hcv, ← hxu s]; exact massOn_mono hd n s ht), e.symm⟩
  have hhi : ∀ s t, x s ≤ t → G n (pt (edge s t)) ∈ α '' Ici v0 := by
    intro s t ht
    obtain ⟨v, hv, e, hcv⟩ := h.bdry n s t
    exact ⟨v, (cge v hv).1 (by rw [hcv, ← hxu s]; exact massOn_mono hd n s ht), e.symm⟩
  -- the half circle
  set a := edge .left (x .left) with ha
  set b := edge .right (x .right) with hb
  have ha' : a = -Real.exp (x .left) := edge_left _
  have hb' : b = Real.exp (x .right) := edge_right _
  have ha0 : a < 0 := by rw [ha']; exact neg_lt_zero.2 (Real.exp_pos _)
  have hb0 : 0 < b := by rw [hb']; exact Real.exp_pos _
  set m : ℝ := (a+b)/2 with hm
  set r : ℝ := (b-a)/2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hmr : m + r = b := by rw [hm, hr]; ring
  have hmr' : m - r = a := by rw [hm, hr]; ring
  have hR0 : Ioo 0 r ⊆ Ioi 0 := fun _ h => h.1
  have hR1 : Ioi r ⊆ Ioi 0 := fun _ h => lt_trans hr0 h
  have e0 : innerHalf a b = {q : ℂ | 0 < q.im ∧ ‖q - m‖ ∈ Ioo 0 r} := by
    ext q
    exact ⟨fun h => ⟨h.1, polar_pos m h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have e1 : outerHalf a b = {q : ℂ | 0 < q.im ∧ ‖q - m‖ ∈ Ioi r} := rfl
  have es : semi a b = (fun θ => par m (r, θ)) '' Ioo 0 π := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨θ, hθ, e⟩ := polar m h1
      rw [show ‖q - m‖ = r from h2] at e
      exact ⟨θ, hθ, e.symm⟩
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [par_im]
        exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
      · show ‖par m (r, θ) - m‖ = r
        rw [par_norm, abs_of_pos hr0]
  have hIc0 : ∀ ρ ∈ Icc 0 r, ∀ θ ∈ Icc 0 π, pt (par m (ρ, θ)) ∈ closure (pt '' innerHalf a b) := by
    intro ρ hρ θ hθ
    refine image_closure_subset_closure_image pt_continuous (mem_image_of_mem _ ?_)
    rw [e0]
    exact region_closure m hR0 (by rw [closure_Ioo hr0.ne]; exact hρ) hθ
  have hIc1 : ∀ ρ, r ≤ ρ → ∀ θ ∈ Icc 0 π, pt (par m (ρ, θ)) ∈ closure (pt '' outerHalf a b) := by
    intro ρ hρ θ hθ
    refine image_closure_subset_closure_image pt_continuous (mem_image_of_mem _ ?_)
    rw [e1]
    exact region_closure m hR1 (by rw [closure_Ioi]; exact hρ) hθ
  have hI0h : pt '' innerHalf a b ⊆ half := by
    rintro _ ⟨q, hq, rfl⟩
    exact pt_half.2 hq.1
  have hI1h : pt '' outerHalf a b ⊆ half := by
    rintro _ ⟨q, hq, rfl⟩
    exact pt_half.2 hq.1
  have hSh : pt '' semi a b ⊆ half := by
    rintro _ ⟨q, hq, rfl⟩
    exact pt_half.2 hq.1
  have hI0c : closure (pt '' innerHalf a b) ⊆ closure half := closure_mono hI0h
  have hI1c : closure (pt '' outerHalf a b) ⊆ closure half := closure_mono hI1h
  have hcont := P.cont n (hJ n)
  -- the loop
  set g : ℝ → Sph := fun θ => G n (pt (par m (r, θ))) with hg
  have hgc : ContinuousOn g (Icc 0 π) := by
    refine hcont.comp (pt_continuous.comp ((par_cont m).comp
      (continuous_const.prodMk continuous_id))).continuousOn fun θ hθ => ?_
    refine pt_closure_half ?_
    show 0 ≤ (par m (r, θ)).im
    rw [par_im]
    exact mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hg0 : g 0 = α v0 := by
    simp only [hg, par_zero, hmr]
    exact hpt .right
  have hgπ : g π = α v0 := by
    simp only [hg, par_pi, hmr']
    exact hpt .left
  have hgS : g '' Ioo 0 π = G n '' (pt '' semi a b) := by
    rw [es, image_image, image_image]
  have hL : loopSet α G n v0 a b = g '' Icc 0 π := by
    unfold loopSet
    rw [← hgS]
    apply Subset.antisymm
    · refine insert_subset ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, hg0⟩ (image_mono Ioo_subset_Icc_self)
    · rintro _ ⟨θ, hθ, rfl⟩
      rcases eq_or_lt_of_le hθ.1 with h0 | h0
      · exact Or.inl (by rw [← h0, hg0])
      rcases eq_or_lt_of_le hθ.2 with hπ | hπ
      · exact Or.inl (by rw [hπ, hgπ])
      exact Or.inr ⟨θ, ⟨h0, hπ⟩, rfl⟩
  have hLI0 : loopSet α G n v0 a b ⊆ G n '' closure (pt '' innerHalf a b) := by
    rw [hL]
    rintro _ ⟨θ, hθ, rfl⟩
    exact mem_image_of_mem _ (hIc0 r ⟨hr0.le, le_rfl⟩ θ hθ)
  have hLI1 : loopSet α G n v0 a b ⊆ G n '' closure (pt '' outerHalf a b) := by
    rw [hL]
    rintro _ ⟨θ, hθ, rfl⟩
    exact mem_image_of_mem _ (hIc1 r le_rfl θ hθ)
  -- the closures of the two half planes
  have hC0 : G n '' closure (pt '' innerHalf a b) ⊆
      G n '' (pt '' innerHalf a b) ∪ G n '' (pt '' semi a b) ∪ α '' Iic v0 := by
    rintro _ ⟨q, hq, rfl⟩
    have hK : closure (pt '' innerHalf a b) ⊆
        pt '' (Metric.closedBall (m:ℂ) r ∩ {w : ℂ | 0 ≤ w.im}) := by
      refine closure_minimal (image_mono fun w hw => ⟨?_, ?_⟩)
        (((isCompact_closedBall _ _).inter_right
          (isClosed_le continuous_const Complex.continuous_im)).image pt_continuous).isClosed
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact hw.2.le
      · exact hw.1.le
    obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hK hq
    rw [Metric.mem_closedBall, dist_eq_norm] at hw1
    rcases eq_or_lt_of_le (show 0 ≤ w.im from hw2) with h0 | h0
    · refine Or.inr ?_
      have ew : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
      rw [ew] at hw1 ⊢
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hw1
      have h1 : a ≤ w.re := by linarith [hw1.1]
      have h2 : w.re ≤ b := by linarith [hw1.2]
      rcases lt_trichotomy w.re 0 with hs | hs | hs
      · have e : w.re = edge .left (Real.log (-w.re)) := by
          rw [edge_left, Real.exp_log (neg_pos.2 hs), neg_neg]
        rw [e]
        refine hlo _ _ ((Real.log_le_iff_le_exp (neg_pos.2 hs)).2 ?_)
        linarith
      · rw [hs, Complex.ofReal_zero]
        refine mem_of_lim P (hJ n) hCIic tendsto_zero_edge zero_mem ?_
        filter_upwards [eventually_le_atBot (x .right)] with t ht
        exact ⟨edge_mem _ _, hlo _ _ ht⟩
      · have e : w.re = edge .right (Real.log w.re) := by rw [edge_right, Real.exp_log hs]
        rw [e]
        refine hlo _ _ ((Real.log_le_iff_le_exp hs).2 ?_)
        linarith
    · refine Or.inl ?_
      rcases eq_or_lt_of_le hw1 with h1 | h1
      · exact Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨h0, h1⟩))
      · exact Or.inl (mem_image_of_mem _ (mem_image_of_mem _ ⟨h0, h1⟩))
  have hC1 : G n '' closure (pt '' outerHalf a b) ⊆
      G n '' (pt '' outerHalf a b) ∪ G n '' (pt '' semi a b) ∪ α '' Ici v0 := by
    rintro _ ⟨q, hq, rfl⟩
    have hre : ∀ w : ℂ, pt w ∈ closure (pt '' outerHalf a b) → r ≤ ‖w - m‖ := by
      intro w hw
      have h1 : w ∈ closure (outerHalf a b) := by
        rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image]
        exact hw
      exact closure_minimal (t := {z : ℂ | r ≤ ‖z - (m:ℂ)‖})
        (fun z (hz : z ∈ outerHalf a b) => (show r < ‖z - (m:ℂ)‖ from hz.2).le)
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm) h1
    by_cases hqh : q ∈ half
    · obtain ⟨w, hw, rfl⟩ := hqh
      refine Or.inl ?_
      rcases eq_or_lt_of_le (hre w hq) with h1 | h1
      · exact Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨hw, h1.symm⟩))
      · exact Or.inl (mem_image_of_mem _ (mem_image_of_mem _ ⟨hw, h1⟩))
    · refine Or.inr ?_
      rcases bdry_cases (hI1c hq) hqh with rfl | ⟨w, rfl⟩
      · refine mem_of_lim P (hJ n) hCIci tendsto_pole_edge pole_closure_half ?_
        filter_upwards [eventually_ge_atTop (x .right)] with t ht
        exact ⟨edge_mem _ _, hhi _ _ ht⟩
      have h1 := hre w hq
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, le_abs] at h1
      rcases h1 with h1 | h1
      · have hw : b ≤ w := by linarith
        have hw0 : 0 < w := lt_of_lt_of_le hb0 hw
        have e : w = edge .right (Real.log w) := by rw [edge_right, Real.exp_log hw0]
        rw [e]
        refine hhi _ _ ((Real.le_log_iff_exp_le hw0).2 ?_)
        linarith
      · have hw : w ≤ a := by linarith
        have hw0 : w < 0 := lt_of_le_of_lt hw ha0
        have e : w = edge .left (Real.log (-w)) := by
          rw [edge_left, Real.exp_log (neg_pos.2 hw0), neg_neg]
        rw [e]
        refine hhi _ _ ((Real.le_log_iff_exp_le (neg_pos.2 hw0)).2 ?_)
        linarith
  -- the two sides
  set K0 : Set ℕ := {k | 0 < (D k).1 ∧ (D k).1 < (D n).1} with hK0
  set K1 : Set ℕ := {k | (D n).1 < (D k).1} with hK1
  set B0 := startSide D α G n v0 a b with hB0
  set B1 := endSide D α G n v0 a b with hB1
  set L := loopSet α G n v0 a b with hLdef
  have eB0 : B0 = (⋃ k ∈ K0, G k '' half) ∪ α '' Iio v0 ∪ G n '' (pt '' innerHalf a b) := rfl
  have eB1 : B1 = (⋃ k ∈ K1, G k '' half) ∪ α '' Ioi v0 ∪ G n '' (pt '' outerHalf a b) := rfl
  have hLeq : L = insert (α v0) (G n '' (pt '' semi a b)) := rfl
  -- closed
  have hcl0 : IsClosed (B0 ∪ L) := by
    have hbd : ∀ k ∈ K0, ∀ q ∈ closure half, q ∉ half → G k q ∈ α '' Iic v0 :=
      fun k hk => bdry_in P (hJ k) hCIic fun s t => by
        obtain ⟨v, hv, e⟩ := hbefore k hk.2 s t
        exact ⟨v, hv.le, e.symm⟩
    have h1 := disc_union_closed P (K := K0) (fun k hk => hk.1) hCIic hbd
    have h2 : IsClosed (G n '' closure (pt '' innerHalf a b)) :=
      (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hI0c)).isClosed
    have e : B0 ∪ L = (⋃ k ∈ K0, G k '' half) ∪ α '' Iic v0 ∪
        G n '' closure (pt '' innerHalf a b) := by
      apply Subset.antisymm
      · rw [eB0]
        refine union_subset (union_subset_union (union_subset_union_right _
          (image_mono Iio_subset_Iic_self)) (image_mono subset_closure)) ?_
        exact hLI0.trans subset_union_right
      · rintro z ((hz | ⟨v, hv, rfl⟩) | hz)
        · exact Or.inl (Or.inl (Or.inl hz))
        · rcases eq_or_lt_of_le (show v ≤ v0 from hv) with h1 | h1
          · exact Or.inr (Or.inl (by rw [h1]))
          · exact Or.inl (Or.inl (Or.inr ⟨v, h1, rfl⟩))
        · rcases hC0 hz with (h1 | h1) | ⟨v, hv, rfl⟩
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h1)
          · rcases eq_or_lt_of_le (show v ≤ v0 from hv) with h1 | h1
            · exact Or.inr (Or.inl (by rw [h1]))
            · exact Or.inl (Or.inl (Or.inr ⟨v, h1, rfl⟩))
    rw [e]
    exact h1.union h2
  have hcl1 : IsClosed (B1 ∪ L) := by
    have hbd : ∀ k ∈ K1, ∀ q ∈ closure half, q ∉ half → G k q ∈ α '' Ici v0 :=
      fun k hk => bdry_in P (hJ k) hCIci fun s t => by
        obtain ⟨v, hv, -, e⟩ := hafter k hk s t
        exact ⟨v, hv.le, e.symm⟩
    have h1 := disc_union_closed P (K := K1) (fun k _ => hJ k) hCIci hbd
    have h2 : IsClosed (G n '' closure (pt '' outerHalf a b)) :=
      (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hI1c)).isClosed
    have e : B1 ∪ L = (⋃ k ∈ K1, G k '' half) ∪ α '' Ici v0 ∪
        G n '' closure (pt '' outerHalf a b) := by
      apply Subset.antisymm
      · rw [eB1]
        refine union_subset (union_subset_union (union_subset_union_right _
          (image_mono Ioi_subset_Ici_self)) (image_mono subset_closure)) ?_
        exact hLI1.trans subset_union_right
      · rintro z ((hz | ⟨v, hv, rfl⟩) | hz)
        · exact Or.inl (Or.inl (Or.inl hz))
        · rcases eq_or_lt_of_le (show v0 ≤ v from hv) with h1 | h1
          · exact Or.inr (Or.inl (by rw [← h1]))
          · exact Or.inl (Or.inl (Or.inr ⟨v, h1, rfl⟩))
        · rcases hC1 hz with (h1 | h1) | ⟨v, hv, rfl⟩
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h1)
          · rcases eq_or_lt_of_le (show v0 ≤ v from hv) with h1 | h1
            · exact Or.inr (Or.inl (by rw [← h1]))
            · exact Or.inl (Or.inl (Or.inr ⟨v, h1, rfl⟩))
    rw [e]
    exact h1.union h2
  -- points of the two sides
  have hs0 : ∀ z ∈ B0, (∃ k, (D k).1 < (D n).1 ∧ z ∈ G k '' half) ∨
      (∃ v, v < v0 ∧ α v = z) ∨ z ∈ G n '' (pt '' innerHalf a b) := by
    rintro z ((hz | ⟨v, hv, e⟩) | hz)
    · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
      exact Or.inl ⟨k, hk.2, hz⟩
    · exact Or.inr (Or.inl ⟨v, hv, e⟩)
    · exact Or.inr (Or.inr hz)
  have hs1 : ∀ z ∈ B1, (∃ k, (D n).1 < (D k).1 ∧ z ∈ G k '' half) ∨
      (∃ v, v0 < v ∧ α v = z) ∨ z ∈ G n '' (pt '' outerHalf a b) := by
    rintro z ((hz | ⟨v, hv, e⟩) | hz)
    · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
      exact Or.inl ⟨k, hk, hz⟩
    · exact Or.inr (Or.inl ⟨v, hv, e⟩)
    · exact Or.inr (Or.inr hz)
  have hoff : ∀ k (w : Sph), w ∈ G k '' half → ∀ v, α v ≠ w := by
    rintro k _ ⟨q, hq, rfl⟩ v e
    exact P.off k (hJ k) q hq ⟨v, e⟩
  have hdis : ∀ j k (w : Sph), w ∈ G j '' half → w ∈ G k '' half → j = k :=
    fun j k w h1 h2 => P.dis j (hJ j) k (hJ k) ⟨w, h1, h2⟩
  have hsub : ∀ {S : Set Sph}, S ⊆ half → ∀ w ∈ G n '' S, w ∈ G n '' half :=
    fun hS w hw => image_mono hS hw
  have hinj : ∀ {S T : Set ℂ}, pt '' S ⊆ half → pt '' T ⊆ half → Disjoint S T →
      ∀ w, w ∈ G n '' (pt '' S) → w ∈ G n '' (pt '' T) → False := by
    rintro S T hS hT hST w ⟨_, ⟨p, hp, rfl⟩, e⟩ ⟨_, ⟨q, hq, rfl⟩, e'⟩
    have := P.inj n (hJ n) (hS (mem_image_of_mem _ hp)) (hT (mem_image_of_mem _ hq))
      (e.trans e'.symm)
    exact disjoint_left.1 hST hp (pt_injective this ▸ hq)
  -- the seam does not come back
  have hsame : ∀ s t : unitInterval, α s = α t → s < 1 → t < 1 →
      (c s < u0 ↔ c t < u0) ∧ (c s ≤ u0 ↔ c t ≤ u0) := fun s t e hs ht =>
    seam_inv hd n u0 hu ((h.quot s t hs ht).1 e)
  have hlt1 : ∀ v : unitInterval, α v ≠ pole → v < 1 := fun v hv =>
    lt_of_le_of_ne v.2.2 fun e => hv ((h.finish v).2 e)
  have hpole1 : α 1 = pole := (h.finish 1).2 rfl
  have hne : ∀ v, v ≠ v0 → α v ≠ α v0 := by
    intro v hv e
    have hv0p : α v0 ≠ pole := fun h' => hv0.ne ((h.finish v0).1 h')
    have hv1 : v < 1 := hlt1 v (e ▸ hv0p)
    have h1 := hsame v v0 e hv1 hv0
    have h2 : c v ≤ u0 := h1.2.2 hc.le
    have h3 : ¬ c v < u0 := fun h' => lt_irrefl u0 (hc ▸ h1.1.1 h')
    exact hv (le_antisymm ((cle v hv1).1 h2) ((cge v hv1).1 (not_lt.1 h3)))
  have hsep : ∀ s t, s < v0 → v0 < t → α s ≠ α t := by
    intro s t hs ht e
    have hs1' : s < 1 := hs.trans hv0
    have htp : α t ≠ pole := fun h' => hs1'.ne ((h.finish s).1 (e.trans h'))
    have ht1 : t < 1 := hlt1 t htp
    have h1 := (hsame s t e hs1' ht1).1.1 ((clt s hs1').2 hs)
    exact lt_asymm ht ((clt t ht1).1 h1)
  have hdisj : Disjoint B0 B1 := by
    refine disjoint_left.2 fun z h0 h1 => ?_
    rcases hs0 z h0 with ⟨j, hj, z0⟩ | ⟨v, hv, z0⟩ | z0 <;>
      rcases hs1 z h1 with ⟨k, hk, z1⟩ | ⟨w, hw, z1⟩ | z1
    · exact lt_asymm (hdis j k z z0 z1 ▸ hj) hk
    · exact hoff j z z0 w z1
    · exact hj.ne (by rw [hdis j n z z0 (hsub hI1h z z1)])
    · exact hoff k z z1 v z0
    · exact hsep v w hv hw (z0.trans z1.symm)
    · exact hoff n z (hsub hI1h z z1) v z0
    · exact hk.ne (by rw [hdis n k z (hsub hI0h z z0) z1])
    · exact hoff n z (hsub hI0h z z0) w z1
    · refine hinj hI0h hI1h (disjoint_left.2 fun q h0 h1 => ?_) z z0 z1
      exact lt_asymm (show ‖q - m‖ < r from h0.2) h1.2
  have hL0 : ∀ z ∈ B0, z ∉ L := by
    intro z h0 hzL
    rcases hzL with hzL | hzL
    · rcases hs0 z h0 with ⟨j, hj, z0⟩ | ⟨v, hv, z0⟩ | z0
      · exact hoff j z z0 v0 hzL.symm
      · exact hne v hv.ne (z0.trans hzL)
      · exact hoff n z (hsub hI0h z z0) v0 hzL.symm
    · rcases hs0 z h0 with ⟨j, hj, z0⟩ | ⟨v, hv, z0⟩ | z0
      · exact hj.ne (by rw [hdis j n z z0 (hsub hSh z hzL)])
      · exact hoff n z (hsub hSh z hzL) v z0
      · refine hinj hI0h hSh (disjoint_left.2 fun q h0 h1 => ?_) z z0 hzL
        exact (show ‖q - m‖ < r from h0.2).ne h1.2
  have hL1 : ∀ z ∈ B1, z ∉ L := by
    intro z h1 hzL
    rcases hzL with hzL | hzL
    · rcases hs1 z h1 with ⟨j, hj, z1⟩ | ⟨v, hv, z1⟩ | z1
      · exact hoff j z z1 v0 hzL.symm
      · exact hne v hv.ne' (z1.trans hzL)
      · exact hoff n z (hsub hI1h z z1) v0 hzL.symm
    · rcases hs1 z h1 with ⟨j, hj, z1⟩ | ⟨v, hv, z1⟩ | z1
      · exact hj.ne (by rw [hdis n j z (hsub hSh z hzL) z1])
      · exact hoff n z (hsub hSh z hzL) v z1
      · refine hinj hI1h hSh (disjoint_left.2 fun q h0 h1 => ?_) z z1 hzL
        exact (show r < ‖q - m‖ from h0.2).ne' h1.2
  have hcov : ∀ z, z ∉ L → z ∈ B0 ∨ z ∈ B1 := by
    intro z hz
    by_cases hzα : z ∈ range α
    · obtain ⟨v, rfl⟩ := hzα
      rcases lt_trichotomy v v0 with h1 | h1 | h1
      · exact Or.inl (Or.inl (Or.inr ⟨v, h1, rfl⟩))
      · exact absurd (Or.inl (by rw [h1])) hz
      · exact Or.inr (Or.inl (Or.inr ⟨v, h1, rfl⟩))
    obtain ⟨k, -, hzk⟩ := P.cov z hzα
    rcases lt_trichotomy (D k).1 (D n).1 with h1 | h1 | h1
    · exact Or.inl (Or.inl (Or.inl (mem_biUnion (show k ∈ K0 from ⟨hd.pos k, h1⟩) hzk)))
    swap
    · exact Or.inr (Or.inl (Or.inl (mem_biUnion (show k ∈ K1 from h1) hzk)))
    rw [hd.times h1] at hzk
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hzk
    rcases lt_trichotomy ‖q - m‖ r with h2 | h2 | h2
    · exact Or.inl (Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨hq, h2⟩)))
    · exact absurd (mem_insert_of_mem _ (mem_image_of_mem (G n)
        (mem_image_of_mem pt (show q ∈ semi a b from ⟨hq, h2⟩)))) hz
    · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨hq, h2⟩)))
  have hunion : B0 ∪ B1 = Lᶜ := by
    ext z
    exact ⟨fun hz => hz.elim (hL0 z) (hL1 z), hcov z⟩
  have hopen : ∀ {X Y : Set Sph}, IsClosed (Y ∪ L) → Disjoint X Y → (∀ z ∈ X, z ∉ L) →
      (∀ z, z ∉ L → z ∈ X ∨ z ∈ Y) → IsOpen X := by
    intro X Y hY hXY hXL hXc
    have e : X = (Y ∪ L)ᶜ := by
      ext z
      constructor
      · intro hz h'
        rcases h' with h' | h'
        · exact disjoint_left.1 hXY hz h'
        · exact hXL z hz h'
      · intro hz
        rcases hXc z (fun h' => hz (Or.inr h')) with h' | h'
        · exact h'
        · exact absurd (Or.inl h') hz
    rw [e]
    exact hY.isOpen_compl
  -- connected
  have hstart : α 0 ∈ α '' Iio v0 := mem_image_of_mem _ hv00
  have hfin : α 1 ∈ α '' Ioi v0 := mem_image_of_mem _ hv0
  have hdisc : ∀ k (w : Sph), w ∈ closure half → G k w ∈ closure (G k '' half) :=
    fun k w hw => (P.cont k (hJ k)).image_closure (mem_image_of_mem _ hw)
  have hreg : ∀ R : Set ℝ, R ⊆ Ioi 0 → IsPreconnected R →
      pt '' {q : ℂ | 0 < q.im ∧ ‖q - m‖ ∈ R} ⊆ half →
      IsPreconnected (G n '' (pt '' {q : ℂ | 0 < q.im ∧ ‖q - m‖ ∈ R})) := by
    intro R hR hRc hsubh
    have h1 : IsPreconnected (pt '' {q : ℂ | 0 < q.im ∧ ‖q - m‖ ∈ R}) := by
      rw [← region_eq m hR]
      exact ((hRc.prod isPreconnected_Ioo).image _ (par_cont m).continuousOn).image _
        pt_continuous.continuousOn
    exact h1.image _ (hcont.mono (hsubh.trans subset_closure))
  have hglue : ∀ (S T : Set Sph) (Q : Sph), IsPreconnected S → IsPreconnected T →
      Q ∈ closure S → Q ∈ T → IsPreconnected (S ∪ T) := by
    intro S T Q hS hT hQS hQT
    have h1 : IsPreconnected (insert Q S) :=
      hS.subset_closure (subset_insert _ _) (insert_subset hQS subset_closure)
    have h2 := h1.union Q (mem_insert _ _) hQT hT
    rwa [insert_union, insert_eq_of_mem (mem_union_right S hQT)] at h2
  have hbase0 : IsPreconnected (G n '' (pt '' innerHalf a b) ∪ α '' Iio v0) := by
    have hev : ∀ᶠ t in atBot, t < x .right ∧ (massOn γ D (Ioi 0) n .right t).toReal < u0 := by
      have : IsFiniteMeasure ((D n).2.length γ .right) := ⟨len_lt_top hd n .right⟩
      have h1 : Tendsto (fun t : ℝ => (D n).2.length γ .right (Iic t)) atBot (𝓝 0) := by
        have h2 := tendsto_measure_iInter_atBot (μ := (D n).2.length γ .right)
          (s := fun t : ℝ => Iic t) (fun _ => measurableSet_Iic.nullMeasurableSet)
          (fun _ _ h => Iic_subset_Iic.2 h) ⟨0, measure_ne_top _ _⟩
        have e : ⋂ t : ℝ, Iic t = ∅ := by
          refine eq_empty_of_forall_notMem fun z hz => ?_
          have := mem_iInter.1 hz (z-1)
          simp at this
          linarith
        rw [e, measure_empty] at h2
        exact h2
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      rw [ENNReal.toReal_zero] at h3
      filter_upwards [eventually_lt_atBot (x .right),
        h3.eventually_lt_const (sub_pos.2 (hu .right).1)] with t ht ht'
      refine ⟨ht, ?_⟩
      have e : {y : ℝ | sgn .right y ≤ t} = Iic t := by
        ext y
        simp [sgn]
      rw [massOn_toReal hd, e]
      simp only [Function.comp] at ht'
      linarith
    obtain ⟨t, ht, htm⟩ := hev.exists
    obtain ⟨v, hv, e, hcv⟩ := h.bdry n .right t
    have hQT : G n (pt ((edge .right t : ℝ) : ℂ)) ∈ α '' Iio v0 :=
      ⟨v, (clt v hv).1 (hcv ▸ htm), e.symm⟩
    have hQS : G n (pt ((edge .right t : ℝ) : ℂ)) ∈ closure (G n '' (pt '' innerHalf a b)) := by
      refine (hcont.mono hI0c).image_closure (mem_image_of_mem _ ?_)
      have htb : Real.exp t < b := by rw [hb']; exact Real.exp_lt_exp.2 ht
      have hta : a ≤ Real.exp t := (ha0.trans (Real.exp_pos t)).le
      rcases le_total m (Real.exp t) with h1 | h1
      · have h2 := hIc0 (Real.exp t - m) ⟨by linarith, by linarith⟩ 0 ⟨le_rfl, Real.pi_pos.le⟩
        rwa [par_zero, add_sub_cancel, ← edge_right] at h2
      · have h2 := hIc0 (m - Real.exp t) ⟨by linarith, by linarith⟩ π ⟨Real.pi_pos.le, le_rfl⟩
        rwa [par_pi, sub_sub_cancel, ← edge_right] at h2
    refine hglue _ _ _ ?_ ((Iio_preconnected v0).image _ P.curve.continuousOn) hQS hQT
    rw [e0] at hI0h ⊢
    exact hreg _ hR0 isPreconnected_Ioo hI0h
  have hbase1 : IsPreconnected (G n '' (pt '' outerHalf a b) ∪ α '' Ioi v0) := by
    have hev : ∀ᶠ t in atTop, x .right < t ∧ u0 < (massOn γ D (Ioi 0) n .right t).toReal := by
      have h1 := (ENNReal.tendsto_toReal (len_lt_top hd n .right).ne).comp
        (tendsto_measure_Iic_atTop ((D n).2.length γ .right))
      filter_upwards [eventually_gt_atTop (x .right),
        h1.eventually_const_lt (show u0 - (sideMass γ D .right (Ioo 0 (D n).1)).toReal <
          ((D n).2.length γ .right univ).toReal by linarith [(hu .right).2])] with t ht ht'
      refine ⟨ht, ?_⟩
      have e : {y : ℝ | sgn .right y ≤ t} = Iic t := by
        ext y
        simp [sgn]
      rw [massOn_toReal hd, e]
      simp only [Function.comp] at ht'
      linarith
    obtain ⟨t, ht, htm⟩ := hev.exists
    obtain ⟨v, hv, e, hcv⟩ := h.bdry n .right t
    have hQT : G n (pt ((edge .right t : ℝ) : ℂ)) ∈ α '' Ioi v0 :=
      ⟨v, (cgt v hv).1 (hcv ▸ htm), e.symm⟩
    have hQS : G n (pt ((edge .right t : ℝ) : ℂ)) ∈ closure (G n '' (pt '' outerHalf a b)) := by
      refine (hcont.mono hI1c).image_closure (mem_image_of_mem _ ?_)
      have htb : b < Real.exp t := by rw [hb']; exact Real.exp_lt_exp.2 ht
      have h2 := hIc1 (Real.exp t - m) (by linarith) 0 ⟨le_rfl, Real.pi_pos.le⟩
      rwa [par_zero, add_sub_cancel, ← edge_right] at h2
    refine hglue _ _ _ ?_ ((Ioi_preconnected v0).image _ P.curve.continuousOn) hQS hQT
    rw [e1] at hI1h ⊢
    exact hreg _ hR1 isPreconnected_Ioi hI1h
  have hside : ∀ (K : Set ℕ) (base B : Set Sph) (z0 : Sph), IsPreconnected base → z0 ∈ base →
      B = (⋃ k ∈ K, G k '' half) ∪ base →
      (∀ k ∈ K, G k (pt ((edge .right 0 : ℝ) : ℂ)) ∈ base) → IsConnected B := by
    intro K base B z0 hbase hz0 e hQ
    refine ⟨⟨z0, e ▸ Or.inr hz0⟩, isPreconnected_of_forall z0 fun y hy => ?_⟩
    rw [e] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨k, hk, hy⟩ := mem_iUnion₂.1 hy
      refine ⟨G k '' half ∪ base, union_subset_union_left _
        (subset_biUnion_of_mem (u := fun k => G k '' half) hk), Or.inr hz0, Or.inl hy, ?_⟩
      have h1 : IsPreconnected (G k '' half) := by
        have h2 : IsPreconnected half := by
          have h3 : IsPreconnected {z : ℂ | 0 < z.im} :=
            (convex_halfSpace_im_gt 0).isPreconnected
          exact h3.image _ pt_continuous.continuousOn
        exact h2.image _ ((P.cont k (hJ k)).mono subset_closure)
      exact hglue _ _ _ h1 hbase (hdisc k _ (edge_mem _ _)) (hQ k hk)
    · exact ⟨base, subset_union_right, hz0, hy, hbase⟩
  have hconn0 : IsConnected B0 := by
    refine hside K0 _ B0 (α 0) hbase0 (Or.inr hstart) ?_ fun k hk => ?_
    · rw [eB0, union_assoc, union_comm (α '' Iio v0)]
    · obtain ⟨v, hv, e⟩ := hbefore k hk.2 .right 0
      exact Or.inr ⟨v, hv, e.symm⟩
  have hconn1 : IsConnected B1 := by
    refine hside K1 _ B1 (α 1) hbase1 (Or.inr hfin) ?_ fun k hk => ?_
    · rw [eB1, union_assoc, union_comm (α '' Ioi v0)]
    · obtain ⟨v, hv, -, e⟩ := hafter k hk .right 0
      exact Or.inr ⟨v, hv, e.symm⟩
  refine
    { compact := ?_
      connected := ?_
      open0 := hopen hcl1 hdisj hL0 hcov
      open1 := hopen hcl0 hdisj.symm hL1 fun z hz => (hcov z hz).symm
      disj := hdisj
      union := hunion
      conn0 := hconn0
      conn1 := hconn1
      closure0 := ?_
      closure1 := ?_
      start := Or.inl (Or.inr ⟨0, hv00, h.start⟩)
      finish := Or.inl (Or.inr ⟨1, hv0, hpole1⟩) }
  · rw [hL]
    exact isCompact_Icc.image_of_continuousOn hgc
  · rw [hL]
    exact (isConnected_Icc Real.pi_pos.le).image _ hgc
  · refine Subset.antisymm (closure_minimal subset_union_left hcl0)
      (union_subset subset_closure (hLI0.trans ((hcont.mono hI0c).image_closure.trans
        (closure_mono ?_))))
    rw [eB0]
    exact subset_union_right
  · refine Subset.antisymm (closure_minimal subset_union_left hcl1)
      (union_subset subset_closure (hLI1.trans ((hcont.mono hI1c).image_closure.trans
        (closure_mono ?_))))
    rw [eB1]
    exact subset_union_right

#print axioms loop_sides

end IGBlueprint.Lib.N76_4
