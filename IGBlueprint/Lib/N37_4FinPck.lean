import IGBlueprint.Lib.N29_7FinTail
import IGBlueprint.Lib.N29_7FinSwal
import IGBlueprint.Lib.N29_7FinSlit
import IGBlueprint.Lib.N29_8PropWalls
import IGBlueprint.Lib.N29_8PropDet

/-!
# Node 37.4: the pockets of a stopped ray in the plane

`Pck e T s₀ s₁ t₀ t₁`: a cell between the line of the ray `e` and its translate which is closed before the time `T`. `reg` is its image in the
plane. `Pck.comp`: this is a component of the complement of the trace at the time `T`, not the exterior one, and the ray does not visit it.
`pocket`: every point which was swallowed before the time `T` is in such a region. `lens`: the calibrated and scaled lens of the region.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin

/-- The line of a fine ray is below its translate. -/
structure Ln (e : PlaneRay) : Prop where
  fine : Fine e
  below : Below e.tipLog (deck 1 ∘ e.tipLog)

/-- The region of a cell in the plane. -/
def reg (e : PlaneRay) (s₀ s₁ t₀ t₁ : ℝ) : Set ℂ := cexp '' (pk ⁻¹' jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁))

/-- A cell which is closed before the time `T`. -/
structure Pck (e : PlaneRay) (T s₀ s₁ t₀ t₁ : ℝ) : Prop where
  cell : Cell e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁
  s1 : s₁ < 1
  t1 : t₁ < 1
  st : lt s₁ ≤ T
  tt : lt t₁ ≤ T

variable {e : PlaneRay} {T s₀ s₁ t₀ t₁ : ℝ} {z : ℂ}

theorem Ln.line' (h : Ln e) : ProperLine (deck 1 ∘ e.tipLog) := N29_7Fin.properLine_deck h.fine

theorem Ln.exp (h : Ln e) (j : ℤ) (t : ℝ) : cexp ((deck j ∘ e.tipLog) t) = e.η t := by
  rw [← h.fine.exp t]; exact N29_5Fin.exp_deck j _

theorem mem_trace_of {t : ℝ} (h : t ≤ T) : e.η t ∈ e.trace T := Or.inr ⟨t, h, rfl⟩

theorem compl_trace (e : PlaneRay) (T : ℝ) : (pt '' e.trace T)ᶜ ∩ {pole}ᶜ = pt '' (e.trace T)ᶜ := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    induction x using OnePoint.rec with
    | infty => exact absurd rfl h2
    | coe z => exact ⟨z, fun h => h1 ⟨z, h, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun ⟨w, hw, he⟩ => hz (OnePoint.coe_injective he ▸ hw), OnePoint.coe_ne_infty z⟩

/-- A swallowed point is never visited. -/
theorem off_later (h : Ln e) (hz : z ∉ e.trace T) (hs : z ∉ e.exterior T) (t : ℝ) : z ≠ e.η t := by
  rintro rfl
  rcases le_or_gt t T with h1 | h1
  · exact hz (mem_trace_of h1)
  have hO : IsOpen (pt '' e.trace T)ᶜ := (isClosed_pt_trace h.fine.gen T).isOpen_compl
  have hm : pt (e.η t) ∈ (pt '' e.trace T)ᶜ := by rintro ⟨w, hw, he⟩; exact hz (OnePoint.coe_injective he ▸ hw)
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 (later_closure h.fine.gen h1.le) _
    (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hm))
  refine hs ?_
  show pt (e.η t) ∈ e.domain T
  have h2 : connectedComponentIn (pt '' e.trace T)ᶜ (pt (e.η t)) = e.domain T :=
    (connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm
  rw [← h2]; exact mem_connectedComponentIn hm

theorem mem_slit (h : Ln e) (hz : z ∉ e.trace T) (hs : z ∉ e.exterior T) : z ∈ slit e := by
  rintro (h0 | ⟨t, ht⟩)
  · exact hz (Or.inl h0)
  · exact off_later h hz hs t ht.symm

namespace Pck
variable (P : Pck e T s₀ s₁ t₀ t₁)
include P

theorem ne_one : (1 : ℂ) ∉ loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁ := by
  rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
  · have hs1 : s < 1 := hs.2.trans_lt P.s1
    rcases Icc_cases (P.cell.sIcc hs) with rfl | rfl | h
    · rw [lineArc_zero] at he; norm_num at he
    · exact lt_irrefl _ hs1
    · exact one_notMem_Diam (he ▸ lineArc_mem h)
  · have hs1 : s < 1 := hs.2.trans_lt P.t1
    rcases Icc_cases (P.cell.tIcc hs) with rfl | rfl | h
    · rw [lineArc_zero] at he; norm_num at he
    · exact lt_irrefl _ hs1
    · exact one_notMem_Diam (he ▸ lineArc_mem h)

/-- The points of the two walls belong to the trace. -/
theorem loop_trace (h : Ln e) {w : ℂ} (hw : pk w ∈ loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁) : cexp w ∈ e.trace T := by
  rcases hw with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
  · obtain ⟨u, hu, rfl⟩ := early_point (f := e.tipLog) ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩ P.st (P.cell.s0.trans hs.1) hs.2 he.symm
    rw [h.fine.exp]; exact mem_trace_of hu
  · obtain ⟨u, hu, rfl⟩ := early_point (f := deck 1 ∘ e.tipLog) ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩ P.tt (P.cell.t0.trans hs.1)
      hs.2 he.symm
    rw [h.exp 1]; exact mem_trace_of hu

/-! ### The boundary of the region -/

omit P in
/-- The projection of the closed diamond, with the left end at the seed. -/
def prj (w : ℂ) : ℂ := if w = -1 then 0 else cexp (unpk w)

omit P in
theorem prj_pk (w : ℂ) : prj (pk w) = cexp w := by
  unfold prj
  rw [ite_eq_right (fun h : pk w = -1 => neg_one_notMem_Diam (h ▸ pk_mem w)), unpk_pk]

omit P in
theorem prj_cont {S : Set ℂ} (hS : ∀ w ∈ S, w ∈ Diam ∨ w = -1) : ContinuousOn prj S := by
  intro w hw
  rcases hS w hw with h | rfl
  · have h1 : ContinuousAt (fun w => cexp (unpk w)) w :=
      Complex.continuous_exp.continuousAt.comp (continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds h))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Diam.mem_nhds h] with y hy
    exact (ite_eq_right (fun h : y = -1 => neg_one_notMem_Diam (h ▸ hy)) : prj y = _).symm
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have h0 : prj (-1) = 0 := ite_eq_left rfl
    have h1 : -1 < squeeze (Real.log ε) := (abs_lt.1 (abs_squeeze_lt _)).1
    refine ⟨squeeze (Real.log ε) + 1, by linarith, fun {y} hy hd => ?_⟩
    rw [h0, dist_zero_right]
    rcases hS y hy with h | rfl
    · rw [← pk_unpk h, prj_pk, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hε, ← strictMono_squeeze.lt_iff_lt, ← pk_re, pk_unpk h]
      have h2 := (Complex.abs_re_le_norm (y - -1)).trans_lt (by rw [← dist_eq_norm]; exact hd)
      have h3 := (abs_lt.1 h2).2
      simp at h3; linarith
    · rw [h0, norm_zero]; exact hε

variable (h : Ln e)
include h

theorem jordan' : LQGMetric.JordanMap.IsJordanCurve (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁) := P.cell.jordan h.fine.line h.line'

omit h in
theorem reg_eq : reg e s₀ s₁ t₀ t₁ = prj '' jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁) := by
  have hD : jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁) ⊆ Diam := P.cell.inside_Diam
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, prj_pk x⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨unpk x, ?_, ?_⟩
    · show pk (unpk x) ∈ jordanIn _; rw [pk_unpk (hD hx)]; exact hx
    · rw [← prj_pk, pk_unpk (hD hx)]

theorem reg_open : IsOpen (reg e s₀ s₁ t₀ t₁) :=
  Complex.isOpenMap_exp _ ((InteractingSLE.WangWu.isOpen_jordanIn (P.jordan' h)).preimage continuous_pk)

theorem reg_conn : IsPreconnected (reg e s₀ s₁ t₀ t₁) := by
  rw [P.reg_eq]
  exact (InteractingSLE.WangWu.isPreconnected_jordanIn (P.jordan' h)).image _ (prj_cont fun _ hw => Or.inl (P.cell.inside_Diam hw))

/-- The closure of the region is bounded and consists of the region and of points of the trace. -/
theorem reg_closure : ∃ K : Set ℂ, IsCompact K ∧ closure (reg e s₀ s₁ t₀ t₁) ⊆ K ∧ K ⊆ reg e s₀ s₁ t₀ t₁ ∪ e.trace T := by
  have hJ := P.jordan' h
  have hcl := InteractingSLE.WangWu.closure_jordanIn hJ
  have hKc : IsCompact (closure (jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁))) :=
    (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
  have hS : ∀ w ∈ closure (jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁)), w ∈ Diam ∨ w = -1 := by
    intro w hw
    rw [hcl] at hw
    rcases hw with hw | hw
    · exact Or.inl (P.cell.inside_Diam hw)
    · rcases P.cell.loop_sub hw with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd (h1 ▸ hw) P.ne_one
      · exact Or.inr h1
  have hK := hKc.image_of_continuousOn (prj_cont hS)
  refine ⟨_, hK, closure_minimal ?_ hK.isClosed, ?_⟩
  · rw [P.reg_eq]; exact image_mono subset_closure
  · rintro _ ⟨w, hw, rfl⟩
    rcases hS w hw with h1 | rfl
    · rw [hcl] at hw
      rcases hw with hw | hw
      · rw [P.reg_eq]; exact Or.inl ⟨w, hw, rfl⟩
      · rw [← pk_unpk h1, prj_pk]
        exact Or.inr (P.loop_trace h (by rw [pk_unpk h1]; exact hw))
    · exact Or.inr (Or.inl (ite_eq_left rfl))

theorem reg_slit : reg e s₀ s₁ t₀ t₁ ⊆ slit e := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨y, hy, he⟩ := P.cell.inside_gap h.fine.line h.line' h.below hw
  rw [slit_eq h.fine]
  exact (bijOn_gap h.fine.line h.below).mapsTo (pk_injective he ▸ hy)

theorem reg_trace : Disjoint (reg e s₀ s₁ t₀ t₁) (e.trace T) := disjoint_left.2 fun w hw hw' => P.reg_slit h hw (by
  rcases hw' with h1 | ⟨t, -, h1⟩
  · exact Or.inl h1
  · exact Or.inr ⟨t, h1⟩)

/-- **The region is a component of the complement of the trace.** -/
theorem comp (hz : z ∈ reg e s₀ s₁ t₀ t₁) : connectedComponentIn (e.trace T)ᶜ z = reg e s₀ s₁ t₀ t₁ := by
  have hzT : z ∈ (e.trace T)ᶜ := disjoint_left.1 (P.reg_trace h) hz
  refine Subset.antisymm (sub_of_frontier isPreconnected_connectedComponentIn ⟨z, mem_connectedComponentIn hzT, hz⟩ ?_)
    ((P.reg_conn h).subset_connectedComponentIn hz fun w hw => disjoint_left.1 (P.reg_trace h) hw)
  obtain ⟨K, -, h1, h2⟩ := P.reg_closure h
  refine disjoint_left.2 fun w hw hwf => ?_
  rcases h2 (h1 hwf.1) with h3 | h3
  · rw [(P.reg_open h).frontier_eq] at hwf; exact hwf.2 h3
  · exact connectedComponentIn_subset _ _ hw h3

/-- **The region is not in the exterior.** -/
theorem not_ext (hz : z ∈ reg e s₀ s₁ t₀ t₁) : z ∉ e.exterior T := by
  intro hx
  have hx : pt z ∈ e.domain T := hx
  obtain ⟨K, hK, h1, h2⟩ := P.reg_closure h
  have hO : IsOpen (pt '' reg e s₀ s₁ t₀ t₁) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (P.reg_open h)
  have hc : closure (pt '' reg e s₀ s₁ t₀ t₁) ⊆ pt '' K :=
    closure_minimal (image_mono (subset_closure.trans h1)) (hK.image OnePoint.continuous_coe).isClosed
  have hne : (e.domain T).Nonempty := ⟨_, hx⟩
  have hp : pole ∈ e.domain T := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
  have hs : e.domain T ⊆ pt '' reg e s₀ s₁ t₀ t₁ := by
    refine sub_of_frontier isPreconnected_connectedComponentIn ⟨_, hx, mem_image_of_mem _ hz⟩ (disjoint_left.2 fun w hw hwf => ?_)
    obtain ⟨y, hy, rfl⟩ := hc hwf.1
    rcases h2 hy with h3 | h3
    · rw [hO.frontier_eq] at hwf; exact hwf.2 (mem_image_of_mem _ h3)
    · exact connectedComponentIn_subset _ _ hw (mem_image_of_mem _ h3)
  obtain ⟨y, -, hy⟩ := hs hp
  exact OnePoint.coe_ne_infty y hy

end Pck

/-! ### Pockets and lenses -/

theorem cell_eq {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s₀' s₁' t₀' t₁' : ℝ}
    (c : Cell f g s₀ s₁ t₀ t₁) (c' : Cell f g s₀' s₁' t₀' t₁') {w : ℂ} (hw : pk w ∈ jordanIn (loop f g s₀ s₁ t₀ t₁))
    (hw' : pk w ∈ jordanIn (loop f g s₀' s₁' t₀' t₁')) : s₀ = s₀' ∧ s₁ = s₁' ∧ t₀ = t₀' ∧ t₁ = t₁' := by
  have h1 := (c.comp_eq hf hg hfg hw).symm.trans (c'.comp_eq hf hg hfg hw')
  have hD : jordanIn (loop f g s₀ s₁ t₀ t₁) ⊆ Diam := c.inside_Diam
  have hD' : jordanIn (loop f g s₀' s₁' t₀' t₁') ⊆ Diam := c'.inside_Diam
  have h2 : jordanIn (loop f g s₀ s₁ t₀ t₁) = jordanIn (loop f g s₀' s₁' t₀' t₁') := by
    rw [← inter_eq_right.2 hD, ← inter_eq_right.2 hD', ← range_pk, ← image_preimage_eq_range_inter,
      ← image_preimage_eq_range_inter, h1]
  have hm : (s₀ + s₁) / 2 ∈ Ioo s₀ s₁ := by constructor <;> linarith [c.slt]
  have h3 : lineArc f ((s₀ + s₁) / 2) ∈ loop f g s₀' s₁' t₀' t₁' := by
    have h4 : lineArc f ((s₀ + s₁) / 2) ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := by
      rw [InteractingSLE.WangWu.closure_jordanIn (c.jordan hf hg)]; exact Or.inr (Or.inl ⟨_, Ioo_subset_Icc_self hm, rfl⟩)
    rw [h2, InteractingSLE.WangWu.closure_jordanIn (c'.jordan hf hg)] at h4
    refine h4.resolve_left fun h5 => ?_
    rw [← h2] at h5
    exact h5.1 (Or.inl ⟨_, Ioo_subset_Icc_self hm, rfl⟩)
  rcases h3 with ⟨s, hs, he⟩ | ⟨t, ht, he⟩
  · have : s = (s₀ + s₁) / 2 := lineArc_injOn hf (c'.sIcc hs) (c.sIcc (Ioo_subset_Icc_self hm)) he
    rw [this] at hs
    exact c.eq_of_overlap hg c' (hs.1.trans_lt hm.2) (hm.1.trans_le hs.2)
  · exact absurd he.symm (c.free _ hm t (c'.tIcc ht))

/-- **Every point which was swallowed is in a pocket.** -/
theorem pocket (h : Ln e) (p : Seed) (hz : z ∉ e.trace T) (hs : z ∉ e.exterior T) :
    ∃ s₀ s₁ t₀ t₁, Pck e T s₀ s₁ t₀ t₁ ∧ z ∈ reg e s₀ s₁ t₀ t₁ := by
  have h1 := mem_slit h hz hs
  rw [slit_eq h.fine] at h1
  obtain ⟨w, hw, rfl⟩ := (bijOn_gap h.fine.line h.below).surjOn h1
  have ha := sheet_zero h.fine p 0
  have hc := (sheet_line h.fine p 0 1).2.1
  have hac : (sheets p 0 e.sequence 1).pos = deck 1 ∘ (sheets p 0 e.sequence 0).pos := by rw [ha, hc]
  have hl0 : ProperLine (sheets p 0 e.sequence 0).pos := by rw [ha]; exact h.fine.line
  have hl1 : ProperLine (sheets p 0 e.sequence 1).pos := by rw [hc]; exact h.line'
  have hb : Below (sheets p 0 e.sequence 0).pos (sheets p 0 e.sequence 1).pos := by rw [ha, hc]; exact h.below
  have hwg : w ∈ (sheets p 0 e.sequence 0).gapRegion (sheets p 0 e.sequence 1) := by rw [gap_sheets h.fine]; exact hw
  obtain ⟨l, hl, hd⟩ := exists_incident hl0 hac hb hwg
  obtain ⟨s₀, s₁, t₀, t₁, c, hen, hex, hroom⟩ := cell_of_incident hl0 hac hb hl
  have hwd : w ∈ points l.dom := hd ▸ mem_connectedComponentIn hwg
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap h.fine p 0 hl
  have hslit : ∀ z ∈ H, ∀ t, cexp (l.liftMap z) ≠ e.η t := by
    intro y hy t he
    have h2 := hL.maps hy
    rw [hd, gap_sheets h.fine] at h2
    have h3 := (bijOn_gap h.fine.line h.below).mapsTo (connectedComponentIn_subset _ _ h2)
    rw [← slit_eq h.fine] at h3
    exact h3 (Or.inr ⟨t, he.symm⟩)
  have hna : ¬ Adm e l.liftMap T := fun hA => by
    obtain ⟨y, hy, he⟩ := hL.surj hwd
    exact hs (by show pt (cexp w) ∈ e.domain T; rw [← he]; exact hA y hy)
  have hτ : ∀ x > 0, τ x ≤ T := fun x hx => not_lt.1 fun h' => hna (C.adm hslit (Or.inl ⟨x, hx, h'⟩))
  have hσ : ∀ x < 0, σ x ≤ T := fun x hx => not_lt.1 fun h' => hna (C.adm hslit (Or.inr ⟨x, hx, h'⟩))
  have key : ∀ {a : Passage} {s : Side} {u₀ u₁ : ℝ}, ProperLine a.pos → a.packedLine.precedes l.entry l.exit →
      (a.packedLine.between l.entry l.exit).openTrace = bank l.chart s → 0 ≤ u₀ → u₀ < u₁ → u₁ ≤ 1 → l.entry = pt (lineArc a.pos u₀) →
      l.exit = pt (lineArc a.pos u₁) → (∀ x ∈ s.ray, ∃ u ≤ T, l.liftMap ((x : ℝ) : ℂ) = a.pos u) → u₁ < 1 ∧ lt u₁ ≤ T := by
    intro a s u₀ u₁ hal hp1 hp2 h0 h01 h1 e0 e1 hx
    have hu0 : u₀ ∈ Icc (0 : ℝ) 1 := ⟨h0, h01.le.trans h1⟩
    have hu1 : u₁ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h01.le, h1⟩
    have hbk : bank l.chart s = pt '' (lineArc a.pos '' Ioo u₀ u₁) := by
      rw [← hp2, e0, e1]; exact (between_eq hal hu0 hu1 h01).2
    have hle : ∀ u ∈ Ioo u₀ u₁, lt u ≤ T := by
      intro u hu
      have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hu.1, hu.2.trans_le h1⟩
      have h3 : pt (lineArc a.pos u) ∈ bank l.chart s := hbk ▸ mem_image_of_mem _ (mem_image_of_mem _ hu)
      obtain ⟨_, ⟨x, hxr, rfl⟩, he⟩ := h3
      obtain ⟨v, hv, h4⟩ := hx x hxr
      have h5 : l.liftMap ((x : ℝ) : ℂ) = a.pos (lt u) := by
        show unpack (l.chart (pt ((x : ℝ) : ℂ))) = _
        have he' : l.chart (pt ((x : ℝ) : ℂ)) = pt (lineArc a.pos u) := he
        rw [he', lineArc_mid huI, unpack_pk]
      rw [← hal.inj (h4.symm.trans h5)]; exact hv
    obtain ⟨r, hr, hrT⟩ := N29_5Fin.exists_lt T
    have hur : u₁ ≤ r := by
      by_contra! hc
      obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt h01 hc)
      have h3 := hle u ⟨(le_max_left _ _).trans_lt hu1, hu2⟩
      have h4 : lt r < lt u := lt_strictMono hr ⟨hr.1.trans ((le_max_right _ _).trans_lt hu1), hu2.trans_le h1⟩ ((le_max_right _ _).trans_lt hu1)
      linarith
    refine ⟨hur.trans_lt hr.2, ?_⟩
    rw [← hrT]
    exact lt_strictMono.monotoneOn ⟨h0.trans_lt h01, hur.trans_lt hr.2⟩ hr hur
  have hr1 := key hl0 hl.2.2.1 hl.2.2.2.2.1 c.s0 c.slt c.s1 hen hex fun x hx =>
    ⟨τ x, hτ x (mem_ray.1.1 hx), by rw [ha]; exact C.wall.right x (mem_ray.1.1 hx)⟩
  have hr2 := key hl1 hl.2.2.2.1 hl.2.2.2.2.2 c.t0 c.tlt c.t1 (by rw [hen, c.opening]) (by rw [hex, c.closing]) fun x hx =>
    ⟨σ x, hσ x (mem_ray.2.1 hx), by rw [hc]; exact C.wall.left x (mem_ray.2.1 hx)⟩
  rw [ha, hc] at c hroom
  refine ⟨s₀, s₁, t₀, t₁, ⟨c, hr1.1, hr2.1, hr1.2, hr2.2⟩, w, ?_, rfl⟩
  have h6 : packed w ∈ l.room := mem_image_of_mem _ hwd
  rw [hroom] at h6
  obtain ⟨y, hy, he⟩ := h6
  have h7 : y = pk w := OnePoint.coe_injective he
  show pk w ∈ jordanIn _
  rw [← h7]; exact hy

end IGBlueprint.Lib.N37_4Fin
