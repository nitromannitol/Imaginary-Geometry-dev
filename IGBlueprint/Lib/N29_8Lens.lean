import IGBlueprint.Lib.N29_8LensDef
import IGBlueprint.Lib.N29_8LensCurve
import IGBlueprint.Lib.N29_7FinWall

/-!
# Node 29.8: a lens closed off by a stopped ray is a lens of the whole ray

`lens_of_stopped : LensOfStopped`. The boundary of the lens is drawn before the time `T`
(`frontier_walls`), so its projection is a bounded component of the complement of the stopped ray. The later
ray stays in the closure of the unbounded component (`later_off`), hence the lens is off both lines. It is
not below the first line and not above the second one, because then its boundary would lie on one line
(`not_side`). So it is a component of the gap.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Lens
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-- A connected set which meets an open set and misses its frontier is inside. -/
theorem sub_of_frontier {X : Type} [TopologicalSpace X] {C D : Set X} (hC : IsPreconnected C)
    (hm : (C ∩ D).Nonempty) (hf : Disjoint C (frontier D)) : C ⊆ D := by
  have hin : ∀ x ∈ C, x ∈ closure D → x ∈ interior D := fun x hx hxD => by
    by_contra h
    exact disjoint_left.1 hf hx ⟨hxD, h⟩
  obtain ⟨x, hx, hxD⟩ := hm
  refine (IsPreconnected.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) (fun y hy => ?_)
    ⟨x, hx, hin x hx (subset_closure hxD)⟩ hC).trans interior_subset
  by_cases hy' : y ∈ closure D
  · exact Or.inl (hin y hy hy')
  · exact Or.inr hy'

section Lens
variable {l : Lens}

theorem dom_open (l : Lens) : IsOpen (points l.dom) := l.dom.isOpen

variable (hv : l.valid)
include hv

theorem dom_image : l.liftMap '' H = points l.dom := by
  refine Subset.antisymm (image_subset_iff.2 fun z hz => (lift_open hv hz).1) fun w hw => ?_
  obtain ⟨p, ⟨z, hz, rfl⟩, he⟩ := hv.1.2.2.1.surjOn (mem_image_of_mem pt hw)
  exact ⟨z, hz, OnePoint.coe_injective he⟩

theorem dom_connected : IsConnected (points l.dom) := by
  have h1 : IsConnected (pt '' points l.dom) := hv.1.2.1.2
  exact ⟨(image_nonempty.1 h1.nonempty), (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h1.isPreconnected⟩

/-- The boundary of the lens consists of its two walls and its two ends. -/
theorem frontier_chart {z : ℂ} (hz : z ∈ frontier (points l.dom)) :
    pt (pk z) = l.entry ∨ pt (pk z) = l.exit ∨ pt (pk z) ∈ bank l.chart .right ∨
      pt (pk z) ∈ bank l.chart .left := by
  have hnot : z ∉ points l.dom := fun h => by
    rw [(dom_open l).frontier_eq] at hz; exact hz.2 h
  have h1 : pt (pk z) ∈ closure l.room := by
    have hc : Continuous fun w : ℂ => packed w := by
      have : (fun w : ℂ => packed w) = fun w => pt (pk w) := funext packed_eq
      rw [this]; exact OnePoint.continuous_coe.comp continuous_pk
    rw [← packed_eq]
    exact image_closure_subset_closure_image hc (mem_image_of_mem _ (frontier_subset_closure hz))
  obtain ⟨x, hx, he⟩ := hv.2.2.2.1.surjOn h1
  rcases x with _ | x
  · exact Or.inr (Or.inl he.symm)
  · have hx' : 0 ≤ x.im := N1_1.mem_closure_half hx
    rcases hx'.eq_or_lt with h | h
    · have hr : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      rcases lt_trichotomy x.re 0 with h0 | h0 | h0
      · refine Or.inr (Or.inr (Or.inr ⟨realPt x.re, ⟨x.re, mem_ray.2.2 h0, rfl⟩, ?_⟩))
        rw [← he]; show l.chart (pt _) = l.chart (pt x); rw [← hr]
      · refine Or.inl (he.symm.trans ?_)
        show l.chart (pt x) = l.chart (pt 0)
        rw [hr, h0, Complex.ofReal_zero]
      · refine Or.inr (Or.inr (Or.inl ⟨realPt x.re, ⟨x.re, mem_ray.1.2 h0, rfl⟩, ?_⟩))
        rw [← he]; show l.chart (pt _) = l.chart (pt x); rw [← hr]
    · exfalso
      obtain ⟨h2, h3⟩ := lift_open hv (show x ∈ H from h)
      have h4 : pk z = pk (l.liftMap x) := OnePoint.coe_injective (he.symm.trans h3)
      exact hnot (pk_injective h4 ▸ h2)

end Lens

/-- A point of the arc of a line with an early compactified time is an early point of the line. -/
theorem early_point {f : ℝ → ℂ} {T s₁ s : ℝ} {z : ℂ} (h1 : s₁ ∈ Ioo (0 : ℝ) 1) (hT : lt s₁ ≤ T) (h0 : 0 ≤ s)
    (hs : s ≤ s₁) (hz : pk z = lineArc f s) : z ∈ f '' Iic T := by
  have hsI : s ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ⟨h0, hs.trans h1.2.le⟩ (f := f) (hz ▸ pk_mem z)
  rw [lineArc_mid hsI] at hz
  exact ⟨lt s, (lt_strictMono.monotoneOn hsI h1 hs).trans hT, (pk_injective hz).symm⟩

/-- **The boundary of a lens of the stopped lines is drawn before the time `T`.** -/
theorem frontier_walls {l : Lens} (hv : l.valid) {a c : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos)
    {T : ℝ} (hw : l.walls (a.packedTo T) (c.packedTo T)) :
    frontier (points l.dom) ⊆ a.pos '' Iic T ∪ c.pos '' Iic T := by
  obtain ⟨s₀, s₁, h0, h01, h1, hT, hen, hex, hb⟩ := stopped_walls ha (entry_ne_exit hv) hw.1
  obtain ⟨t₀, t₁, k0, k01, k1, kT, -, -, kb⟩ := stopped_walls hc (entry_ne_exit hv) hw.2.1
  intro z hz
  rcases frontier_chart hv hz with h | h | h | h
  · exact Or.inl (early_point h1 hT h0 h01.le (OnePoint.coe_injective (h.trans hen)))
  · exact Or.inl (early_point h1 hT (h0.trans h01.le) le_rfl (OnePoint.coe_injective (h.trans hex)))
  · rw [← hw.2.2.1, hb] at h
    obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := h
    exact Or.inl (early_point h1 hT (h0.trans hs.1.le) hs.2.le (OnePoint.coe_injective he).symm)
  · rw [← hw.2.2.2, kb] at h
    obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := h
    exact Or.inr (early_point k1 kT (k0.trans hs.1.le) hs.2.le (OnePoint.coe_injective he).symm)

/-- **The later ray does not enter a bounded region which is closed off by the earlier ray.** -/
theorem later_off {e : PlaneRay} (hf : Fine e) {T : ℝ} {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D)
    (hK : IsCompact (closure D)) (hoff : ∀ z ∈ D, ∀ t ≤ T, Complex.exp z ≠ e.η t)
    (hfr : ∀ z ∈ frontier D, ∃ t ≤ T, Complex.exp z = e.η t) :
    ∀ z ∈ D, ∀ t, Complex.exp z ≠ e.η t := by
  intro z hz t he
  rcases le_total t T with h | h
  · exact hoff z hz t h he
  set P : Set Sph := pt '' (Complex.exp '' D) with hP
  have hPo : IsOpen P := OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ hDo)
  have hPc : IsPreconnected P := (hDc.image _ Complex.continuous_exp.continuousOn).image _
    OnePoint.continuous_coe.continuousOn
  have hPt : P ⊆ (pt '' e.trace T)ᶜ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨w, hw, hwe⟩
    have hwe : w = Complex.exp x := OnePoint.coe_injective hwe
    rcases hw with rfl | ⟨s, hs, rfl⟩
    · exact Complex.exp_ne_zero _ hwe.symm
    · exact hoff x hx s hs hwe.symm
  -- the later point is in the closure of the exterior, so the region meets the exterior
  have h1 := later_closure hf.gen h
  obtain ⟨y, hyP, hyD⟩ := mem_closure_iff.1 h1 P hPo (by rw [← he]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
  -- the exterior misses the frontier of the region
  have hcl : closure P ⊆ pt '' (Complex.exp '' closure D) :=
    closure_minimal (image_mono (image_mono subset_closure))
      ((hK.image Complex.continuous_exp).image OnePoint.continuous_coe).isClosed
  have hfrP : Disjoint (e.domain T) (frontier P) := by
    refine disjoint_left.2 fun x hx hxf => ?_
    rw [hPo.frontier_eq] at hxf
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hcl hxf.1
    have hwf : w ∈ frontier D := by
      rw [hDo.frontier_eq]; exact ⟨hw, fun hwD => hxf.2 ⟨_, ⟨w, hwD, rfl⟩, rfl⟩⟩
    obtain ⟨s, hs, hse⟩ := hfr w hwf
    exact N21_3.unboundedComp_subset _ hx ⟨_, Or.inr ⟨s, hs, rfl⟩, by rw [← hse]⟩
  have hsub : e.domain T ⊆ P := sub_of_frontier isPreconnected_connectedComponentIn ⟨y, hyD, hyP⟩ hfrP
  have hpole : pole ∈ e.domain T := mem_connectedComponentIn fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  obtain ⟨_, _, hw⟩ := hsub hpole
  exact OnePoint.coe_ne_infty _ hw

/-- A bounded region with its boundary on the lines `f` and `g` does not contain a point on a side of `f`
which is free of `g`. -/
theorem not_side {f g : ℝ → ℂ} {D S : Set ℂ} (hDb : IsBounded D) (hS : IsPreconnected S) (hSb : ¬ IsBounded S)
    (hfr : frontier D ⊆ range f ∪ range g) (hSf : ∀ t, f t ∉ S) (hSg : ∀ t, g t ∉ S) : Disjoint S D := by
  by_contra h
  rw [not_disjoint_iff_nonempty_inter] at h
  refine hSb (hDb.subset (sub_of_frontier hS h (disjoint_left.2 fun x hx hxf => ?_)))
  rcases hfr hxf with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact hSf t hx
  · exact hSg t hx

theorem unbounded_axis {S : Set ℂ} (h : ∀ R : ℝ, ∃ y : ℝ, R < |y| ∧ (y : ℂ) * Complex.I ∈ S) : ¬ IsBounded S := by
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨y, hy, hyS⟩ := h R
  have := hR _ hyS
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
  linarith

/-- **The rest of the ray cannot enter a closed lens.** -/
theorem lens_of_stopped : LensOfStopped := by
  intro e hf hb p θ T l hv hK hw hd
  have a1 := sheet_zero hf p θ
  have c1 := (sheet_line hf p θ 1).2.1
  have hfl := hf.line
  have hgl := N29_7Fin.properLine_deck hf
  set f := e.tipLog with hfdef
  set g := deck 1 ∘ f with hgdef
  have hexp : ∀ t, Complex.exp (g t) = e.η t := fun t => by rw [← hf.exp t]; exact N29_5Fin.exp_deck 1 _
  have hfr0 : frontier (points l.dom) ⊆ f '' Iic T ∪ g '' Iic T := by
    have := frontier_walls hv (by rw [a1]; exact hfl) (by rw [c1]; exact hgl) hw
    rwa [a1, c1] at this
  have hfr : frontier (points l.dom) ⊆ range f ∪ range g :=
    hfr0.trans (union_subset_union (image_subset_range _ _) (image_subset_range _ _))
  have hD := dom_connected hv
  have hoff := later_off hf (T := T) (dom_open l) hD.isPreconnected hK
    (fun z hz t ht he => disjoint_left.1 hd ⟨z, hz, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, by rw [a1, hf.exp, he]⟩)
    (fun z hz => by
      rcases hfr0 hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact ⟨t, ht, hf.exp t⟩
      · exact ⟨t, ht, hexp t⟩)
  have hDf : points l.dom ⊆ (range f)ᶜ := by
    rintro z hz ⟨t, rfl⟩; exact hoff _ hz t (hf.exp t)
  have hDg : points l.dom ⊆ (range g)ᶜ := by
    rintro z hz ⟨t, rfl⟩; exact hoff _ hz t (hexp t)
  have hbd : IsBounded (points l.dom) := hK.isBounded.subset subset_closure
  obtain ⟨fu, fd, fdis, fun', fuc, fdc, -, ⟨Y, hY⟩⟩ := hfl.sides
  obtain ⟨gu, gd, gdis, gun, guc, gdc, ⟨Z, hZ⟩, -⟩ := hgl.sides
  have n1 : Disjoint (downSet f) (points l.dom) := by
    refine not_side hbd fdc (unbounded_axis fun R => ⟨min Y (-|R| - 1), ?_, hY _ (min_le_left _ _)⟩) hfr
      (fun t => (range_notMem_sides hfl t).2) fun t => hb.up hgl t
    have h1 := min_le_right Y (-|R| - 1)
    have h2 := neg_abs_le (min Y (-|R| - 1))
    linarith [le_abs_self R]
  have n2 : Disjoint (upSet g) (points l.dom) := by
    refine not_side hbd guc (unbounded_axis fun R => ⟨max Z (|R| + 1), ?_, hZ _ (le_max_left _ _)⟩)
      (hfr.trans (union_comm _ _).subset) (fun t => (range_notMem_sides hgl t).1) fun t => hb.down hfl t
    have h1 := le_max_right Z (|R| + 1)
    have h2 := le_abs_self (max Z (|R| + 1))
    linarith [le_abs_self R]
  have hgap : points l.dom ⊆ Gap f g := fun z hz => by
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hDf hz (mem_range_of_notMem hfl h fun h' => disjoint_left.1 n1 h' hz)
    · by_contra h
      exact hDg hz (mem_range_of_notMem hgl (fun h' => disjoint_left.1 n2 h' hz) h)
  refine ⟨hv, ?_, ?_⟩
  · show IsComp (Gap (sheets p θ e.sequence 0).pos (sheets p θ e.sequence 1).pos) (points l.dom)
    rw [a1, c1]
    obtain ⟨z, hz⟩ := hD.nonempty
    refine ⟨z, hgap hz, Subset.antisymm (hD.isPreconnected.subset_connectedComponentIn hz hgap) ?_⟩
    refine sub_of_frontier isPreconnected_connectedComponentIn ⟨z, mem_connectedComponentIn (hgap hz), hz⟩
      (disjoint_left.2 fun x hx hxf => ?_)
    have hxG := connectedComponentIn_subset _ _ hx
    rcases hfr hxf with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (range_notMem_sides hfl t).1 hxG.1
    · exact (range_notMem_sides hgl t).2 hxG.2
  · have hee := entry_ne_exit hv
    obtain ⟨h1, h2⟩ := whole_walls (a := sheets p θ e.sequence 0) (by rw [a1]; exact hfl) hee hw.1
    obtain ⟨h3, h4⟩ := whole_walls (a := sheets p θ e.sequence 1) (by rw [c1]; exact hgl) hee hw.2.1
    exact ⟨h1, h3, h2.trans hw.2.2.1, h4.trans hw.2.2.2⟩

end IGBlueprint.Lib.N29_8Lens
