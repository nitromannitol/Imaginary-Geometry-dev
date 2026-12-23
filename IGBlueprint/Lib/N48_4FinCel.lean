import IGBlueprint.Lib.N48_4FinDck

/-!
# Node 48.4: the lenses along each of the two walls

`Wal a c T f Z u w`: on the wall `f` (one of the two lines) the lens `l` covers the parameters `(u l, w l)`, the components of the complement
of the closed set `Z` of contacts, in the order of its own boundary ray. `exists_wal`: this holds for both walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

/-- **The lenses along one wall.** -/
structure Wal (a c : Passage) (T : Set Lens) (f : ℝ → ℂ) (Z : Set ℝ) (u w : Lens → ℝ) : Prop where
  line : ProperLine f
  Zs : Z ⊆ Icc 0 1
  zero : (0:ℝ) ∈ Z
  one : (1:ℝ) ∈ Z
  uZ : ∀ l ∈ T, u l ∈ Z
  wZ : ∀ l ∈ T, w l ∈ Z
  en : ∀ l ∈ T, l.entry = pt (lineArc f (u l))
  ex : ∀ l ∈ T, l.exit = pt (lineArc f (w l))
  uw : ∀ l ∈ T, u l < w l
  free : ∀ l ∈ T, ∀ y ∈ Ioo (u l) (w l), y ∉ Z
  gap : ∀ y ∈ Icc (0:ℝ) 1, y ∉ Z → ∃ l ∈ T, y ∈ Ioo (u l) (w l)
  thin : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ z ∈ Ioo x y, z ∉ Z
  uni : ∀ l ∈ T, ∀ l' ∈ T, u l = u l' → w l = w l' → l = l'
  ends : ∀ l ∈ T, ∀ y ∈ Z, pt (lineArc f y) ∈ closure l.room → y = u l ∨ y = w l
  kon : ∀ y ∈ Icc (0:ℝ) 1, pt (lineArc f y) ∈ a.packedLine.trace ∩ c.packedLine.trace ↔ y ∈ Z
  hit : ∀ z ∈ range a.pos ∩ range c.pos, ∃ y ∈ Z, lineArc f y = pk z
  con : ∀ y ∈ Z, y ∈ Ioo (0:ℝ) 1 → ∃ z ∈ range a.pos ∩ range c.pos, lineArc f y = pk z
  par : ∀ l ∈ T, ∀ y y', u l < y → y < y' → y' < w l → ∃ x x' : ℝ, ((0 < x ∧ x < x') ∨ (x' < x ∧ x < 0)) ∧
    l.chart (realPt x) = pt (lineArc f y) ∧ l.chart (realPt x') = pt (lineArc f y')

/-- A path along an arc from its start is monotone. -/
theorem arc_order {X : Type*} [TopologicalSpace X] [T2Space X] {lam g : ℝ → X} (hc : ContinuousOn lam (Icc 0 1)) (hi : InjOn lam (Icc 0 1))
    {u w : ℝ} (hu : 0 ≤ u) (hw : w ≤ 1) (hg : ContinuousOn g (Ici 0)) (gi : InjOn g (Ici 0)) (g0 : g 0 = lam u)
    (him : g '' Ioi 0 = lam '' Ioo u w) {y y' : ℝ} (h1 : u < y) (h2 : y < y') (h3 : y' < w) :
    ∃ x x', 0 < x ∧ x < x' ∧ g x = lam y ∧ g x' = lam y' := by
  have m1 : lam y ∈ g '' Ioi 0 := him ▸ ⟨y, ⟨h1, h2.trans h3⟩, rfl⟩
  have m2 : lam y' ∈ g '' Ioi 0 := him ▸ ⟨y', ⟨h1.trans h2, h3⟩, rfl⟩
  obtain ⟨x, hx, ex⟩ := m1
  obtain ⟨x', hx', ex'⟩ := m2
  refine ⟨x, x', hx, ?_, ex, ex'⟩
  have hK : IsPreconnected (g '' Icc 0 x') := isPreconnected_Icc.image _ (hg.mono fun r hr => hr.1)
  have hy01 : y ∈ Icc (0:ℝ) 1 := ⟨hu.trans h1.le, ((h2.trans h3).le).trans hw⟩
  have c1 : IsClosed (lam '' Icc 0 y) := (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_right hy01.2))).isClosed
  have c2 : IsClosed (lam '' Icc y 1) := (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_left hy01.1))).isClosed
  have hsub : g '' Icc 0 x' ⊆ lam '' Icc 0 y ∪ lam '' Icc y 1 := by
    rintro _ ⟨r, hr, rfl⟩
    have : g r ∈ lam '' Icc 0 1 := by
      rcases hr.1.eq_or_lt with h | h
      · rw [← h, g0]; exact ⟨u, ⟨hu, by linarith⟩, rfl⟩
      · have : g r ∈ lam '' Ioo u w := him ▸ ⟨r, h, rfl⟩
        exact image_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hu hw)) this
    rwa [← image_union, Icc_union_Icc_eq_Icc hy01.1 hy01.2]
  obtain ⟨p, ⟨r, hr, rfl⟩, ⟨s, hs, e1⟩, t, ht, e2⟩ := isPreconnected_closed_iff.1 hK _ _ c1 c2 hsub
    ⟨g 0, ⟨0, ⟨le_rfl, le_of_lt hx'⟩, rfl⟩, u, ⟨hu, h1.le⟩, g0.symm⟩ ⟨g x', ⟨x', ⟨le_of_lt hx', le_rfl⟩, rfl⟩, y', ⟨h2.le, h3.le.trans hw⟩, ex'.symm⟩
  have hst := hi ⟨hs.1, hs.2.trans hy01.2⟩ ⟨hy01.1.trans ht.1, ht.2⟩ (e1.trans e2.symm)
  have hsy : s = y := le_antisymm hs.2 (hst ▸ ht.1)
  rw [hsy, ← ex] at e1
  have hxr : x = r := gi (show x ∈ Ici 0 from (show 0 < x from hx).le) (show r ∈ Ici 0 from hr.1) e1
  rw [hxr]
  refine lt_of_le_of_ne hr.2 fun h => h2.ne ?_
  have hy'01 : y' ∈ Icc (0:ℝ) 1 := ⟨hy01.1.trans h2.le, h3.le.trans hw⟩
  exact hi hy01 hy'01 (by rw [← ex, ← ex', hxr, h])

/-- The boundary ray of a lens along its wall. -/
theorem par_of {l : Lens} (hv : l.valid) (e : Side) {f : ℝ → ℂ} (hf : ProperLine f) {u w : ℝ} (hu : 0 ≤ u) (hw : w ≤ 1)
    (he : l.entry = pt (lineArc f u)) (hb : bank l.chart e = pt '' (lineArc f '' Ioo u w)) {y y' : ℝ}
    (h1 : u < y) (h2 : y < y') (h3 : y' < w) : ∃ x x' : ℝ, ((0 < x ∧ x < x') ∨ (x' < x ∧ x < 0)) ∧
    l.chart (realPt x) = pt (lineArc f y) ∧ l.chart (realPt x') = pt (lineArc f y') := by
  have hs : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  have hc : Continuous fun x : ℝ => realPt (e.sign * x) := by
    have : Continuous fun x : ℝ => ((e.sign * x : ℝ) : ℂ) := by fun_prop
    exact OnePoint.continuous_coe.comp this
  have hm : ∀ x : ℝ, realPt (e.sign * x) ∈ closure half := fun x => N9_8.realPt_mem_closure_half _
  obtain ⟨x, x', a1, a2, a3, a4⟩ := arc_order (lam := fun t => pt (lineArc f t)) (g := fun x => l.chart (realPt (e.sign * x)))
    (OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hf))
    (fun s hs t ht h => lineArc_injOn hf hs ht (OnePoint.coe_injective h)) hu hw
    (hv.2.2.1.comp hc.continuousOn fun x _ => hm x)
    (fun s _ t _ h => mul_left_cancel₀ hs (by
      have := hv.2.2.2.1.injOn (hm s) (hm t) h
      exact Complex.ofReal_injective (OnePoint.coe_injective this)))
    (by show l.chart (realPt (e.sign * 0)) = _; rw [mul_zero, ← he]; simp [Lens.entry, realPt])
    (by
      rw [show (fun t => pt (lineArc f t)) = pt ∘ lineArc f from rfl, image_comp, ← hb]
      unfold bank Side.physicalRay
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx : 0 < x := hx
        refine ⟨_, ⟨e.sign * x, ?_, rfl⟩, rfl⟩
        show 0 < e.sign * (e.sign * x)
        cases e <;> simpa [Side.sign] using hx
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hx : 0 < e.sign * x := hx
        refine ⟨e.sign * x, hx, ?_⟩
        show l.chart (realPt (e.sign * (e.sign * x))) = _
        congr 2
        cases e <;> simp [Side.sign]) h1 h2 h3
  refine ⟨e.sign * x, e.sign * x', ?_, a3, a4⟩
  cases e
  · right; constructor <;> (simp only [Side.sign]; linarith)
  · left; constructor <;> (simp only [Side.sign]; linarith)

theorem lt_sig (x : ℝ) : lt (Real.sigmoid x) = x := by
  unfold lt
  have h1 : 1 - Real.sigmoid x = Real.sigmoid (-x) := (Real.sigmoid_neg x).symm
  rw [h1, ← Real.sigmoid_mul_rexp_neg, div_mul_eq_div_div, div_self (Real.sigmoid_pos x).ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

theorem sig_mem (x : ℝ) : Real.sigmoid x ∈ Ioo (0:ℝ) 1 := ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩

theorem sig_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Real.sigmoid (lt t) = t :=
  lt_strictMono.injOn (sig_mem _) ht (lt_sig _)

theorem arc_sig (f : ℝ → ℂ) (x : ℝ) : lineArc f (Real.sigmoid x) = pk (f x) := by rw [lineArc_mid (sig_mem x), lt_sig]

variable {a c : Passage} {T : Set Lens} {l l' : Lens} {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : ℝ}

/-- A lens in a cell. -/
theorem Str.lens_of_cell (H : Str a c) (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) : ∃ l : Lens, l.incident a c ∧
    points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
  have hJ := H.jor h
  have hne : (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)).Nonempty := by
    have h1 : lineArc a.pos s₀ ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) :=
      InteractingSLE.WangWu.mem_closure_jordanIn hJ (.inl ⟨s₀, left_mem_Icc.2 h.slt.le, rfl⟩)
    exact closure_nonempty_iff.1 ⟨_, h1⟩
  obtain ⟨w, hw⟩ := hne
  obtain ⟨z, rfl⟩ : w ∈ range pk := range_pk ▸ h.inside_Diam hw
  have hz : z ∈ a.gapRegion c := (pk_injective.mem_set_image).1 (h.inside_gap H.la H.lc H.h1 hw)
  obtain ⟨l, h1, h2⟩ := N40_4Fin.exists_incident H.la H.lc H.h1 H.h2 hz
  exact ⟨l, h1, h2.trans (h.comp_eq H.la H.lc H.h1 hw)⟩

/-- The cell is determined by the domain of the lens. -/
theorem Str.cof_uniq (H : Str a c) (h : Cof a c l s₀ s₁ t₀ t₁) (h' : Cell a.pos c.pos s₀' s₁' t₀' t₁')
    (e : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁')) : s₀ = s₀' ∧ s₁ = s₁' ∧ t₀ = t₀' ∧ t₁ = t₁' := by
  have h1 : pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) = pt '' jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁') := by
    rw [← h.room]
    show packed '' points l.dom = _
    rw [show (packed : ℂ → Sph) = pt ∘ pk from rfl, image_comp, e, image_preimage_eq_of_subset (range_pk ▸ h'.inside_Diam)]
  have h2 : jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) = jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁') :=
    image_injective.2 (fun x y he => OnePoint.coe_injective he) h1
  obtain ⟨y, hy⟩ := exists_between h.cell.slt
  have h3 : lineArc a.pos y ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) :=
    InteractingSLE.WangWu.mem_closure_jordanIn (H.jor h.cell) (.inl ⟨y, Ioo_subset_Icc_self hy, rfl⟩)
  exact H.meet_cell h.cell h' h3 (h2 ▸ h3) fun ⟨_, t, ht, e⟩ => h.cell.free y hy t ht e.symm

theorem Cof.closure_room (H : Str a c) (h : Cof a c l s₀ s₁ t₀ t₁) :
    closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
  rw [h.room, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (H.jor h.cell))]

/-- **The lenses along both walls.** -/
theorem exists_wal (H : Str a c) (inc : ∀ l ∈ T, l.incident a c)
    (all : ∀ l : Lens, l.incident a c → ∃ l' ∈ T, points l'.dom = points l.dom)
    (one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l') :
    ∃ s₀ s₁ t₀ t₁ : Lens → ℝ, (∀ l ∈ T, Cof a c l (s₀ l) (s₁ l) (t₀ l) (t₁ l)) ∧
      Wal a c T a.pos (Con a c) s₀ s₁ ∧ Wal a c T c.pos (Con c a) t₀ t₁ := by
  classical
  have h0 : ∀ l : Lens, ∃ r : ℝ × ℝ × ℝ × ℝ, l ∈ T → Cof a c l r.1 r.2.1 r.2.2.1 r.2.2.2 := fun l => by
    by_cases hl : l ∈ T
    · obtain ⟨s₀, s₁, t₀, t₁, h⟩ := H.cof (inc l hl)
      exact ⟨(s₀, s₁, t₀, t₁), fun _ => h⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose r hr using h0
  have hcell : ∀ {s₀ s₁ t₀ t₁ : ℝ}, Cell a.pos c.pos s₀ s₁ t₀ t₁ → ∃ l ∈ T, (r l).1 = s₀ ∧ (r l).2.1 = s₁ ∧ (r l).2.2.1 = t₀ ∧ (r l).2.2.2 = t₁ := by
    intro s₀ s₁ t₀ t₁ h
    obtain ⟨l, h1, h2⟩ := H.lens_of_cell h
    obtain ⟨l', h3, h4⟩ := all l h1
    exact ⟨l', h3, H.cof_uniq (hr l' h3) h (h4.trans h2)⟩
  have hsame : ∀ l ∈ T, ∀ l' ∈ T, (r l).1 = (r l').1 ∧ (r l).2.1 = (r l').2.1 ∧ (r l).2.2.1 = (r l').2.2.1 ∧ (r l).2.2.2 = (r l').2.2.2 → l = l' := by
    rintro l hl l' hl' ⟨e1, e2, e3, e4⟩
    refine one l hl l' hl' ?_
    have h1 := (hr l hl).room
    rw [e1, e2, e3, e4, ← (hr l' hl').room] at h1
    have h2 : pt '' (pk '' points l.dom) = pt '' (pk '' points l'.dom) := by rw [← image_comp, ← image_comp]; exact h1
    exact image_injective.2 pk_injective (image_injective.2 (fun x y he => OnePoint.coe_injective he) h2)
  -- the closed room and the lines
  have key : ∀ l ∈ T, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, lineArc a.pos s = lineArc c.pos t → pt (lineArc a.pos s) ∈ closure l.room →
      (s = (r l).1 ∧ t = (r l).2.2.1) ∨ (s = (r l).2.1 ∧ t = (r l).2.2.2) := by
    intro l hl s hs t ht e hm
    have h := hr l hl
    rw [h.closure_room H] at hm
    obtain ⟨w, hw, hwe⟩ := hm
    have hwe : w = lineArc a.pos s := OnePoint.coe_injective hwe
    subst hwe
    have hsI := h.cell.mem_times H.la H.la H.lc (N29_5Fin.Below.refl _) H.h1 h.cell.s0I h.cell.s1I h.cell.slt rfl rfl hs hw
    rcases hsI.1.eq_or_lt with h1 | h1
    · refine .inl ⟨h1.symm, lineArc_injOn H.lc ht h.cell.t0I ?_⟩
      rw [← e, ← h1, h.cell.opening]
    rcases hsI.2.eq_or_lt with h2 | h2
    · refine .inr ⟨h2, lineArc_injOn H.lc ht h.cell.t1I ?_⟩
      rw [← e, h2, h.cell.closing]
    · exact absurd e (h.cell.free s ⟨h1, h2⟩ t ht)
  -- contacts in the plane
  have hcon : ∀ {f g : ℝ → ℂ}, ProperLine f → ProperLine g → ∀ y ∈ Ioo (0:ℝ) 1, lineArc f y ∈ lineArc g '' Icc 0 1 →
      ∃ z ∈ range f ∩ range g, lineArc f y = pk z := by
    rintro f g hf hg y hy ⟨x, hx, e⟩
    have hx' : x ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam hx (e ▸ lineArc_mem hy)
    rw [lineArc_mid hy, lineArc_mid hx'] at e
    exact ⟨f (lt y), ⟨⟨_, rfl⟩, _, pk_injective e⟩, lineArc_mid hy⟩
  have hthin : ∀ {f g : ℝ → ℂ}, ProperLine f → ProperLine g → (∀ u v : ℝ, u < v → ¬ f '' Icc u v ⊆ range g) →
      ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ z ∈ Ioo x y, lineArc f z ∉ lineArc g '' Icc 0 1 := by
    intro f g hf hg hn x y hx hxy hy
    obtain ⟨x', x1, x2⟩ := exists_between hxy
    obtain ⟨y', y1, y2⟩ := exists_between x2
    have hx' : x' ∈ Ioo (0:ℝ) 1 := ⟨hx.trans_lt x1, x2.trans_le hy⟩
    have hy' : y' ∈ Ioo (0:ℝ) 1 := ⟨hx'.1.trans y1, y2.trans_le hy⟩
    have h1 := hn _ _ (lt_strictMono hx' hy' y1)
    rw [not_subset] at h1
    obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := h1
    have e1 : x' ≤ Real.sigmoid v := by rw [← sig_lt hx']; exact Real.sigmoid_monotone hv.1
    have e2 : Real.sigmoid v ≤ y' := by rw [← sig_lt hy']; exact Real.sigmoid_monotone hv.2
    refine ⟨Real.sigmoid v, ⟨x1.trans_le e1, e2.trans_lt y2⟩, ?_⟩
    rintro ⟨s, hs, e⟩
    have hs' : s ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam hs (e ▸ lineArc_mem (sig_mem v))
    rw [arc_sig, lineArc_mid hs'] at e
    exact hv' ⟨_, pk_injective e⟩
  have z01 : ∀ {f g : ℝ → ℂ}, lineArc f 0 ∈ lineArc g '' Icc 0 1 ∧ lineArc f 1 ∈ lineArc g '' Icc 0 1 := fun {f g} =>
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by rw [lineArc_zero, lineArc_zero]⟩, 1, ⟨zero_le_one, le_rfl⟩, by rw [lineArc_one, lineArc_one]⟩
  refine ⟨fun l => (r l).1, fun l => (r l).2.1, fun l => (r l).2.2.1, fun l => (r l).2.2.2, hr, ?_, ?_⟩
  · refine ⟨H.la, fun y hy => hy.1, ⟨⟨le_rfl, zero_le_one⟩, z01.1⟩, ⟨⟨zero_le_one, le_rfl⟩, z01.2⟩, fun l hl => ?_, fun l hl => ?_,
      fun l hl => (hr l hl).en, fun l hl => (hr l hl).ex, fun l hl => (hr l hl).cell.slt, fun l hl y hy hyZ => ?_, fun y hy hyZ => ?_,
      fun x y hx hxy hy => ?_, fun l hl l' hl' e1 e2 => ?_, fun l hl y hy hm => ?_, fun y hy => ?_, fun z hz => ?_, fun y hy hy' => ?_, fun l hl y y' h1 h2 h3 => ?_⟩
    · exact ⟨(hr l hl).cell.s0I, _, (hr l hl).cell.t0I, (hr l hl).cell.opening.symm⟩
    · exact ⟨(hr l hl).cell.s1I, _, (hr l hl).cell.t1I, (hr l hl).cell.closing.symm⟩
    · obtain ⟨-, t, ht, e⟩ := hyZ
      exact (hr l hl).cell.free y hy t ht e.symm
    · obtain ⟨s₀, s₁, t₀, t₁, h, hy'⟩ := H.cell_a hy hyZ
      obtain ⟨l, hl, e1, e2, -, -⟩ := hcell h
      refine ⟨l, hl, ?_⟩
      show y ∈ Ioo (r l).1 (r l).2.1
      rwa [e1, e2]
    · obtain ⟨z, hz, h⟩ := hthin H.la H.lc H.na x y hx hxy hy
      exact ⟨z, hz, fun h' => h h'.2⟩
    · refine hsame l hl l' hl' ⟨e1, e2, lineArc_injOn H.lc (hr l hl).cell.t0I (hr l' hl').cell.t0I ?_,
        lineArc_injOn H.lc (hr l hl).cell.t1I (hr l' hl').cell.t1I ?_⟩
      · rw [← (hr l hl).cell.opening, ← (hr l' hl').cell.opening]; exact congrArg _ e1
      · rw [← (hr l hl).cell.closing, ← (hr l' hl').cell.closing]; exact congrArg _ e2
    · obtain ⟨h1, t, ht, e⟩ := hy
      exact (key l hl y h1 t ht e.symm hm).imp And.left And.left
    · rw [packed_trace H.la, packed_trace H.lc]
      exact ⟨fun h => ⟨hy, (OnePoint.coe_injective.mem_set_image).1 h.2⟩, fun h => ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, _, h.2, rfl⟩⟩
    · obtain ⟨⟨s, rfl⟩, t, ht⟩ := hz
      exact ⟨Real.sigmoid s, ⟨Ioo_subset_Icc_self (sig_mem s), Real.sigmoid t, Ioo_subset_Icc_self (sig_mem t), by rw [arc_sig, arc_sig, ht]⟩, arc_sig _ _⟩
    · exact hcon H.la H.lc y hy' hy.2
    · have h := hr l hl
      have hb := (inc l hl).2.2.2.2.1
      rw [h.en, h.ex, (between_eq H.la h.cell.s0I h.cell.s1I h.cell.slt).2] at hb
      exact par_of (inc l hl).1 .right H.la h.cell.s0 h.cell.s1 h.en hb.symm h1 h2 h3
  · have en' : ∀ l ∈ T, l.entry = pt (lineArc c.pos (r l).2.2.1) := fun l hl => by rw [(hr l hl).en, (hr l hl).cell.opening]
    have ex' : ∀ l ∈ T, l.exit = pt (lineArc c.pos (r l).2.2.2) := fun l hl => by rw [(hr l hl).ex, (hr l hl).cell.closing]
    refine ⟨H.lc, fun y hy => hy.1, ⟨⟨le_rfl, zero_le_one⟩, z01.1⟩, ⟨⟨zero_le_one, le_rfl⟩, z01.2⟩, fun l hl => ?_, fun l hl => ?_,
      en', ex', fun l hl => (hr l hl).cell.tlt, fun l hl y hy hyZ => ?_, fun y hy hyZ => ?_,
      fun x y hx hxy hy => ?_, fun l hl l' hl' e1 e2 => ?_, fun l hl y hy hm => ?_, fun y hy => ?_, fun z hz => ?_, fun y hy hy' => ?_, fun l hl y y' h1 h2 h3 => ?_⟩
    · exact ⟨(hr l hl).cell.t0I, _, (hr l hl).cell.s0I, (hr l hl).cell.opening⟩
    · exact ⟨(hr l hl).cell.t1I, _, (hr l hl).cell.s1I, (hr l hl).cell.closing⟩
    · obtain ⟨-, t, ht, e⟩ := hyZ
      exact H.free_c (hr l hl).cell y hy t ht e
    · obtain ⟨s₀, s₁, t₀, t₁, h, hy'⟩ := H.cell_c hy hyZ
      obtain ⟨l, hl, -, -, e1, e2⟩ := hcell h
      refine ⟨l, hl, ?_⟩
      show y ∈ Ioo (r l).2.2.1 (r l).2.2.2
      rwa [e1, e2]
    · obtain ⟨z, hz, h⟩ := hthin H.lc H.la H.nc x y hx hxy hy
      exact ⟨z, hz, fun h' => h h'.2⟩
    · refine hsame l hl l' hl' ⟨lineArc_injOn H.la (hr l hl).cell.s0I (hr l' hl').cell.s0I ?_,
        lineArc_injOn H.la (hr l hl).cell.s1I (hr l' hl').cell.s1I ?_, e1, e2⟩
      · rw [(hr l hl).cell.opening, (hr l' hl').cell.opening]; exact congrArg _ e1
      · rw [(hr l hl).cell.closing, (hr l' hl').cell.closing]; exact congrArg _ e2
    · obtain ⟨h1, t, ht, e⟩ := hy
      rw [← e] at hm
      exact (key l hl t ht y h1 e hm).imp And.right And.right
    · rw [packed_trace H.la, packed_trace H.lc]
      exact ⟨fun h => ⟨hy, (OnePoint.coe_injective.mem_set_image).1 h.1⟩, fun h => ⟨⟨_, h.2, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩⟩
    · obtain ⟨⟨s, hs⟩, t, rfl⟩ := hz
      exact ⟨Real.sigmoid t, ⟨Ioo_subset_Icc_self (sig_mem t), Real.sigmoid s, Ioo_subset_Icc_self (sig_mem s), by rw [arc_sig, arc_sig, hs]⟩, arc_sig _ _⟩
    · obtain ⟨z, hz, e⟩ := hcon H.lc H.la y hy' hy.2
      exact ⟨z, hz.symm, e⟩
    · have h := hr l hl
      have hb := (inc l hl).2.2.2.2.2
      rw [en' l hl, ex' l hl, (between_eq H.lc h.cell.t0I h.cell.t1I h.cell.tlt).2] at hb
      exact par_of (inc l hl).1 .left H.lc h.cell.t0 h.cell.t1 (en' l hl) hb.symm h1 h2 h3

end IGBlueprint.Lib.N48_4Fin
