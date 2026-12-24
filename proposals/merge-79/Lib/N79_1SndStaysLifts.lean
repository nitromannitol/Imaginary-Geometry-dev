import IGBlueprint.Lib.N79_1SndStaysPinch

/-!
# The lifts of the grown piece are disjoint when the force point does not move

The image of the horizontal segment from the new force point to the outer edge, continued by two horizontal rays, is a
proper line through the old force point which meets no lift of the grown piece elsewhere.  A connected union of lifts
which has a base point below the force point and one above it would have to cross that line.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Stays

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open scoped Real Classical

theorem liftsApart : LiftsApart := by
  intro I J A B G T Φ Φc g hc h2 hB ho hfin hx
  have sI := strip_facts I g.markI
  have sJ := strip_facts J g.markJ
  have hr := g.reads
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨αc, αi, hpt, α0, αre, -, -, htr, -, -⟩ := line_facts I J A T g.markI g.line g.time g.stub
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  set d : ℝ := I.driver with hd
  set F : ℝ := I.force with hF
  have α0' : α 0 = (d : ℂ) * Complex.I := α0
  have dF : d < F ∧ F < d + 2 * π := by
    have h := g.sepI
    have h1 := h.1
    have h2 := h.2
    simp only [fullTurn] at h2
    exact ⟨by linarith, by linarith⟩
  -- the piece meets no point of the base within one period below the force point, after its start
  have nobase : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 0 → ∀ y ∈ Icc (F - 2 * π) F, α u ≠ (y : ℂ) * Complex.I := by
    intro u hu u0 y hy e
    have p1 : (A.part 0 T).Prefix B := IGBlueprint.Lib.StrongMarkov.prefix_trans
      (show (A.part 0 T).Prefix A from ⟨T, ⟨g.time.1.le, g.time.2.le⟩, rfl⟩) hB
    obtain ⟨S, hS, eS⟩ := p1
    have t1 : (A.part 0 T).trace = B.run '' Icc 0 S := by
      rw [← eS]
      exact IGBlueprint.Lib.N15_1.trace_part B le_rfl hS.1 hS.2
    have m : (A.part 0 T).run u ∈ B.trace := by
      have h : (A.part 0 T).run u ∈ B.run '' Icc 0 S := t1 ▸ mem_image_of_mem _ hu
      obtain ⟨t, ht, et⟩ := h
      exact ⟨t, ⟨ht.1, ht.2.trans hS.2⟩, et⟩
    have bs : B.start = pt ((d : ℂ) * Complex.I) := (ho.1 false).2.1
    have e' : (A.part 0 T).run u = pt ((y : ℂ) * Complex.I) := by
      rw [hpt u hu]; exact congrArg pt e
    refine Set.disjoint_left.1 ho.2.1 (show (A.part 0 T).run u ∈ B.trace \ {B.start} from ⟨m, fun h => u0 ?_⟩) ?_
    · have h' : pt ((y : ℂ) * Complex.I) = pt ((d : ℂ) * Complex.I) := by
        rw [← e', ← bs]; exact h
      refine αi hu (left_mem_Icc.2 zero_le_one) ?_
      show α u = α 0
      rw [e, α0']; exact OnePoint.coe_injective h'
    · rw [e']
      refine mem_image_of_mem _ ⟨y, ?_, rfl⟩
      simp only [fullTurn]; exact hy
  -- the line through the old force point
  set x : ℂ := (F : ℂ) * Complex.I with hxx
  set c : ℂ := (J.force : ℂ) * Complex.I with hcc
  set cl : ℝ → ℝ := fun t => max 0 (min t J.modulus) with hcl
  set L : ℝ → ℂ := fun t => Φc (c + (cl t : ℂ)) + ((min t 0 + max (t - J.modulus) 0 : ℝ) : ℂ) with hL
  have cre : c.re = 0 := by simp [hcc]
  have clm : ∀ t, c + (cl t : ℂ) ∈ closedStrip J.modulus := by
    intro t
    have : (c + (cl t : ℂ)).re = cl t := by simp [cre]
    show (c + (cl t : ℂ)).re ∈ Icc 0 J.modulus
    rw [this]; exact ⟨le_max_left _ _, max_le mJ.le (min_le_right _ _)⟩
  have Lc : Continuous L := by
    have h1 : Continuous fun t => Φc (c + (cl t : ℂ)) :=
      hc.cont.comp_continuous (by fun_prop) clm
    exact h1.add (by fun_prop)
  have L1 : ∀ t ≤ 0, L t = x + (t : ℂ) := by
    intro t ht
    have e1 : cl t = 0 := by
      show max 0 (min t J.modulus) = 0
      exact max_eq_left ((min_le_left _ _).trans ht)
    show Φc (c + (cl t : ℂ)) + _ = _
    rw [e1, min_eq_left ht, max_eq_right (by linarith : t - J.modulus ≤ 0), add_zero, ofReal_zero, add_zero, hx]
  have L2 : ∀ t ∈ Ioo 0 J.modulus, c + (t : ℂ) ∈ J.openStrip ∧ L t = Φ (c + (t : ℂ)) := by
    intro t ht
    have m : c + (t : ℂ) ∈ J.openStrip := by
      have : (c + (t : ℂ)).re = t := by simp [cre]
      show (c + (t : ℂ)).re ∈ Ioo 0 J.modulus
      rw [this]; exact ht
    have e1 : cl t = t := by
      show max 0 (min t J.modulus) = t
      rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
    refine ⟨m, ?_⟩
    show Φc (c + (cl t : ℂ)) + _ = _
    rw [e1, min_eq_right ht.1.le, max_eq_right (by linarith [ht.2] : t - J.modulus ≤ 0), add_zero, ofReal_zero,
      add_zero, hc.eq m]
  have edge : (Φc (c + (J.modulus : ℂ))).re = I.modulus := by
    have m : c + (J.modulus : ℂ) ∈ closedStrip J.modulus := by
      have : (c + (J.modulus : ℂ)).re = J.modulus := by simp [cre]
      show (c + (J.modulus : ℂ)).re ∈ Icc 0 J.modulus
      rw [this]; exact ⟨mJ.le, le_rfl⟩
    exact (hc.edge _ m).1 (by simp [cre])
  have re1 : ∀ t ≤ 0, (L t).re = t := fun t ht => by rw [L1 t ht]; simp [hxx]
  have re2 : ∀ t ∈ Ioo 0 J.modulus, (L t).re ∈ Ioo 0 I.modulus := fun t ht => by
    obtain ⟨m, e⟩ := L2 t ht
    rw [e]; exact (hr.2.1 _ m).1
  have re3 : ∀ t, J.modulus ≤ t → (L t).re = I.modulus + (t - J.modulus) := by
    intro t ht
    have e1 : cl t = J.modulus := by
      show max 0 (min t J.modulus) = J.modulus
      rw [min_eq_right ht, max_eq_right mJ.le]
    show (Φc (c + (cl t : ℂ)) + _).re = _
    rw [e1, min_eq_right (mJ.le.trans ht), max_eq_left (by linarith : 0 ≤ t - J.modulus), zero_add, add_re, edge,
      ofReal_re]
  have which : ∀ t, (t ≤ 0 ∧ (L t).re = t ∧ (L t).re ≤ 0) ∨
      (t ∈ Ioo 0 J.modulus ∧ (L t).re ∈ Ioo 0 I.modulus) ∨
      (J.modulus ≤ t ∧ (L t).re = I.modulus + (t - J.modulus) ∧ I.modulus ≤ (L t).re) := by
    intro t
    rcases le_or_gt t 0 with h | h
    · exact Or.inl ⟨h, re1 t h, by rw [re1 t h]; exact h⟩
    rcases lt_or_ge t J.modulus with h' | h'
    · exact Or.inr (Or.inl ⟨⟨h, h'⟩, re2 t ⟨h, h'⟩⟩)
    · exact Or.inr (Or.inr ⟨h', re3 t h', by rw [re3 t h']; linarith⟩)
  have Li : Function.Injective L := by
    intro s t e
    have er := congrArg Complex.re e
    rcases which s with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases which t with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
    · linarith
    · linarith [k2.1]
    · linarith
    · linarith [h2.1]
    · obtain ⟨ms, es⟩ := L2 s h1
      obtain ⟨mt, et⟩ := L2 t k1
      have lp : J.logPoint (c + (s : ℂ)) = J.logPoint (c + (t : ℂ)) := by
        rw [← (hr.2.1 _ ms).2, ← (hr.2.1 _ mt).2, ← es, ← et, e]
      obtain ⟨n, hn⟩ := (sJ.inj _ ms _ mt).1 (by rw [lp])
      have := congrArg Complex.re hn
      simp [τ] at this
      exact this.symm
    · linarith [h2.2]
    · linarith
    · linarith [k2.2]
    · linarith
  have pl : ProperLine L := by
    refine ⟨Lc, Li, ?_, ?_⟩
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact (re1 t ht).symm
    · have h : Tendsto (fun t : ℝ => I.modulus - J.modulus + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop J.modulus] with t ht
      show _ = (L t).re
      rw [re3 t ht]; ring
  -- a lift of a point of the piece is on the line only at the old force point
  have off : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, α u + k * τ ≠ x → α u + k * τ ∉ range L := by
    rintro u hu k ne ⟨t, e⟩
    have wre : (α u + k * τ).re = (α u).re := by simp [τ]
    have er := congrArg Complex.re e
    rw [wre] at er
    rcases which t with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have t0 : t = 0 := le_antisymm h1 (by rw [← h2, er]; exact (αre u hu).1)
      rw [t0, L1 0 le_rfl, ofReal_zero, add_zero] at e
      exact ne e.symm
    · obtain ⟨m, et⟩ := L2 t h1
      have h4 : J.logPoint (c + (t : ℂ)) ∈ J.region := sJ.mem _ m
      rw [← (hr.2.1 _ m).2, ← et, e, sI.per] at h4
      have h5 : I.logPoint (α u) ∈ J.stub.trace := by
        rw [htr]; exact Or.inr ⟨u, hu, rfl⟩
      exact h4.2 fun h' => connectedComponentIn_subset _ _ h' h5
    · exact absurd (αre u hu).2 (not_lt.2 (er ▸ h3))
  -- so no connected set which misses the line has base points on both sides of the old force point
  have sep : ∀ K : Set ℂ, IsPreconnected K → (∀ w ∈ K, w ∉ range L) → ∀ y1 < F, ∀ y2, F < y2 →
      (y1 : ℂ) * Complex.I ∈ K → (y2 : ℂ) * Complex.I ∈ K → False := by
    intro K Kc Kn y1 h1 y2 h2 m1 m2
    obtain ⟨hU, hD, hdis, hcov, -⟩ := pl.sides
    have ray : ∀ s : Set ℝ, IsPreconnected s → F ∉ s → ∀ a ∈ s, ∀ b ∈ s,
        (a : ℂ) * Complex.I ∈ connectedComponentIn (range L)ᶜ ((b : ℂ) * Complex.I) := by
      intro s sc Fs a ha b hb
      refine (sc.image _ (by fun_prop : ContinuousOn (fun y : ℝ => (y : ℂ) * Complex.I) s)).subset_connectedComponentIn
        ⟨b, hb, rfl⟩ ?_ ⟨a, ha, rfl⟩
      rintro _ ⟨y, hy, rfl⟩ ⟨t, e⟩
      have er : (L t).re = 0 := by rw [e]; simp
      have t0 : t = 0 := by
        rcases which t with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
        · rw [← k2, er]
        · exact absurd er k2.1.ne'
        · exact absurd (er ▸ k3) (not_le.2 mI)
      rw [t0, L1 0 le_rfl, ofReal_zero, add_zero] at e
      have := congrArg Complex.im e
      simp [hxx] at this
      exact Fs (this ▸ hy)
    have dn : (y1 : ℂ) * Complex.I ∈ downSet L := by
      show ∀ᶠ y : ℝ in atBot, (y1 : ℂ) * Complex.I ∈ connectedComponentIn (range L)ᶜ ((y : ℂ) * Complex.I)
      filter_upwards [eventually_lt_atBot F] with y hy
      exact ray (Iio F) isPreconnected_Iio (lt_irrefl F) y1 h1 y hy
    have up : (y2 : ℂ) * Complex.I ∈ upSet L := by
      show ∀ᶠ y : ℝ in atTop, (y2 : ℂ) * Complex.I ∈ connectedComponentIn (range L)ᶜ ((y : ℂ) * Complex.I)
      filter_upwards [eventually_gt_atTop F] with y hy
      exact ray (Ioi F) isPreconnected_Ioi (lt_irrefl F) y2 h2 y hy
    have KD : K ⊆ downSet L := by
      refine Kc.subset_left_of_subset_union hD hU hdis.symm (fun w hw => ?_) ⟨_, m1, dn⟩
      have : w ∈ upSet L ∪ downSet L := by rw [hcov]; exact Kn w hw
      exact this.symm
    exact Set.disjoint_left.1 hdis up (KD m2)
  -- the lifts of an initial part
  have start : ∀ k : ℤ, α 0 + k * τ = ((d + 2 * π * k : ℝ) : ℂ) * Complex.I := by
    intro k
    rw [α0']; simp only [τ]; push_cast; ring
  have start_ne : ∀ k : ℤ, α 0 + k * τ ≠ x := by
    intro k e
    rw [start] at e
    have := congrArg Complex.im e
    simp [hxx] at this
    rcases lt_trichotomy k 0 with h | h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_pos, dF.1, dF.2]
    · subst h
      simp at this
      linarith [dF.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      nlinarith [Real.pi_pos, dF.1, dF.2]
  have arc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, IsPreconnected ((fun u => α u + k * τ) '' Icc 0 v) := fun v hv k =>
    isPreconnected_Icc.image _ ((αc.mono (Icc_subset_Icc_right hv.2)).add continuousOn_const)
  -- the piece meets the base only where it starts
  have base : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re = 0 → u = 0 := by
    intro u hu ure
    by_contra une
    set Z : Set ℝ := Icc 0 1 ∩ α ⁻¹' {w : ℂ | w.re = 0 ∧ w.im ∉ Ioo (F - 2 * π) F} with hZ
    have onbase : ∀ v ∈ Icc (0 : ℝ) 1, v ≠ 0 → (α v).re = 0 → (α v).im ∉ Icc (F - 2 * π) F := by
      intro v hv v0 vre h
      refine nobase v hv v0 _ h ?_
      apply Complex.ext <;> simp [vre]
    have Zc : IsCompact Z := by
      have cl : IsClosed {w : ℂ | w.re = 0 ∧ w.im ∉ Ioo (F - 2 * π) F} :=
        (isClosed_eq Complex.continuous_re continuous_const).inter (isOpen_Ioo.preimage Complex.continuous_im).isClosed_compl
      exact isCompact_Icc.of_isClosed_subset (αc.preimage_isClosed_of_isClosed isClosed_Icc cl) inter_subset_left
    have Zne : Z.Nonempty := ⟨u, hu, ure, fun h => onbase u hu une ure (Ioo_subset_Icc_self h)⟩
    obtain ⟨u0, ⟨u01, u0re, u0im⟩, least⟩ := Zc.exists_isLeast Zne
    have u00 : u0 ≠ 0 := by
      intro h
      rw [h, α0'] at u0im
      exact u0im (by simp; exact ⟨by linarith [dF.2], dF.1⟩)
    have yn := onbase u0 u01 u00 u0re
    set y : ℝ := (α u0).im with hy
    have e0 : α u0 = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [u0re, hy]
    have inner : ∀ v ∈ Icc (0 : ℝ) u0, v ≠ 0 → v ≠ u0 → 0 < (α v).re := by
      intro v hv v0 vu
      have v1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans u01.2⟩
      refine lt_of_le_of_ne (αre v v1).1 fun h => vu (le_antisymm hv.2 (least ?_))
      exact ⟨v1, h.symm, fun h' => onbase v v1 v0 h.symm (Ioo_subset_Icc_self h')⟩
    have miss : ∀ k : ℤ, α u0 + k * τ ≠ x → ∀ w ∈ (fun u => α u + k * τ) '' Icc 0 u0, w ∉ range L := by
      rintro k ne _ ⟨v, hv, rfl⟩
      have v1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans u01.2⟩
      refine off v v1 k ?_
      by_cases h0 : v = 0
      · rw [h0]; exact start_ne k
      by_cases h1 : v = u0
      · rw [h1]; exact ne
      intro h
      have := congrArg Complex.re h
      have p := inner v hv h0 h1
      simp [τ, hxx] at this
      linarith
    have lift0 : ∀ k : ℤ, α u0 + k * τ = ((y + 2 * π * k : ℝ) : ℂ) * Complex.I := by
      intro k
      rw [e0]; simp only [τ]; push_cast; ring
    have ne0 : ∀ k : ℤ, y + 2 * π * k ≠ F → α u0 + k * τ ≠ x := by
      intro k h e
      rw [lift0] at e
      have := congrArg Complex.im e
      simp [hxx] at this
      exact h this
    have ends : ∀ k : ℤ, ((d + 2 * π * k : ℝ) : ℂ) * Complex.I ∈ (fun u => α u + k * τ) '' Icc 0 u0 ∧
        ((y + 2 * π * k : ℝ) : ℂ) * Complex.I ∈ (fun u => α u + k * τ) '' Icc 0 u0 := fun k =>
      ⟨⟨0, left_mem_Icc.2 u01.1, start k⟩, ⟨u0, right_mem_Icc.2 u01.1, lift0 k⟩⟩
    rcases not_and_or.1 yn with h | h
    · -- the contact is more than a period below the force point
      have h' : y < F - 2 * π := not_le.1 h
      have m := miss 1 (ne0 1 (by push_cast; linarith))
      have e := ends 1
      refine sep _ (arc u0 u01 1) m (y + 2 * π * (1 : ℤ)) (by push_cast; linarith)
        (d + 2 * π * (1 : ℤ)) (by push_cast; linarith [dF.2]) e.2 e.1
    · -- the contact is above the force point
      have h' : F < y := not_le.1 h
      have m := miss 0 (ne0 0 (by simp; exact h'.ne'))
      have e := ends 0
      refine sep _ (arc u0 u01 0) m (d + 2 * π * (0 : ℤ)) (by simp; exact dF.1)
        (y + 2 * π * (0 : ℤ)) (by simpa using h') e.1 e.2
  refine ⟨fun u hu u' hu' n e => ?_, base⟩
  change α u' = α u + n * τ at e
  by_contra n0
  have miss : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, ∀ w ∈ (fun u => α u + k * τ) '' Icc 0 v, w ∉ range L := by
    rintro v hv k _ ⟨s, hs, rfl⟩
    have s1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hv.2⟩
    refine off s s1 k ?_
    by_cases h0 : s = 0
    · rw [h0]; exact start_ne k
    intro h
    have := congrArg Complex.re h
    simp [τ, hxx] at this
    exact h0 (base s s1 this)
  -- shift so that both starting points are on the base, one of them the old one
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m = 0 ∧ 0 < n) ∨ (m = -n ∧ n < 0) := by
    rcases lt_or_gt_of_ne n0 with h | h
    · exact ⟨-n, Or.inr ⟨rfl, h⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  set K : Set ℂ := (fun s => α s + m * τ) '' Icc 0 u' ∪ (fun s => α s + (n + m : ℤ) * τ) '' Icc 0 u with hK
  have Kc : IsPreconnected K := by
    refine IsPreconnected.union (α u' + m * τ) ⟨u', right_mem_Icc.2 hu'.1, rfl⟩ ⟨u, right_mem_Icc.2 hu.1, ?_⟩
      (arc u' hu' m) (arc u hu (n + m))
    show α u + ((n + m : ℤ) : ℂ) * τ = α u' + m * τ
    rw [e]; push_cast; ring
  have Kn : ∀ w ∈ K, w ∉ range L := fun w hw =>
    hw.elim (miss u' hu' m w) (miss u hu (n + m) w)
  have m1 : ((d + 2 * π * m : ℝ) : ℂ) * Complex.I ∈ K := Or.inl ⟨0, left_mem_Icc.2 hu'.1, start m⟩
  have m2 : ((d + 2 * π * (n + m : ℤ) : ℝ) : ℂ) * Complex.I ∈ K := Or.inr ⟨0, left_mem_Icc.2 hu.1, start (n + m)⟩
  rcases hm with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    refine sep K Kc Kn _ ?_ _ ?_ m1 m2
    · simp; exact dF.1
    · push_cast; nlinarith [Real.pi_pos, dF.2]
  · have n1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    refine sep K Kc Kn _ ?_ _ ?_ m2 m1
    · simp; exact dF.1
    · push_cast; nlinarith [Real.pi_pos, dF.2]

/-- Line 2 stays in the closure of the image as soon as the points on the right of the two paths are joined. -/
theorem staysImage_right (h : RightOfCutJoin) : StaysImage := staysImage_apart liftsApart h

end IGBlueprint.Root79Stays

#check @IGBlueprint.Root79Stays.staysImage_right
