import IGBlueprint.Lib.N11_1FinStpDefs
import IGBlueprint.Lib.N11_1FinOneGeo
import IGBlueprint.Lib.N4_3Start

/-! # Node 11.1, `Step`: elementary facts on twins

* `first_ok`, `flip_ok`: the component of zero and the exchange of the two experiments.
* `covers_of_follows`, `follows_of_covers`: the two forms of the comparison of the curves.
* `exists_open`: the image of the common domain is relatively open in the closed half-plane. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpBase

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinStpDefs IGBlueprint.Lib.N11_1FinOne

variable {k : ℝ} {s : Twin} {t : Bool} {a b : Stage}

/-! ### The component of zero and the exchange -/

theorem first_sub : (first s).G ⊆ s.G := ordConnectedComponent_subset

theorem first_dom : (first s).dom ⊆ s.dom := union_subset_union_right _ (image_mono first_sub)

theorem first_ord : (first s).G.OrdConnected := inferInstanceAs (ordConnectedComponent s.G 0).OrdConnected

theorem first_ok (h : s.Ok k) : (first s).Ok k where
  ready := h.ready
  diff := h.diff
  inj := h.inj
  maps := h.maps
  lift := h.lift
  op := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    exact mem_of_superset (ordConnectedComponent_mem_nhds.2 (h.op.mem_nhds (first_sub hx)))
      (ordConnectedComponent_eq (show uIcc 0 x ⊆ s.G from hx)).symm.subset
  zero := mem_ordConnectedComponent.2 (by simpa using h.zero)
  base := h.base
  ext := fun _ x hx => h.ext _ x (first_sub hx)
  mono := fun t => (h.mono t).mono first_sub
  arg := fun _ x hx => h.arg _ x (first_sub hx)
  heights := fun x hx => h.heights x (first_sub hx)
  off := fun m hm hx => h.off m hm (first_sub hx)
  gaps := fun x hx y hy _ => Or.inl (first_ord.out hx hy)

theorem flip_ok (h : s.Ok k) : (flip s).Ok k where
  ready := fun _ => h.ready _
  diff := fun _ => h.diff _
  inj := fun _ => h.inj _
  maps := fun _ => h.maps _
  lift := fun _ => h.lift _
  op := h.op
  zero := h.zero
  base := fun _ => h.base _
  ext := fun _ => h.ext _
  mono := fun _ => h.mono _
  arg := fun _ => h.arg _
  heights := fun x hx => (h.heights x hx).mono fun _ hy => hy.symm
  off := h.off
  gaps := h.gaps

theorem covers_flip : Covers (flip s) t a b ↔ Covers s (!t) a b := Iff.rfl

theorem lands_flip {τ : ℝ≥0} {x : ℝ} (h : Lands (flip s) t a τ x) : Lands s (!t) a τ x := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

theorem lands_flip' {τ : ℝ≥0} {x : ℝ} (h : Lands s (!t) a τ x) : Lands (flip s) t a τ x := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

theorem meets_flip {τ σ : ℝ≥0} {x : ℝ} : Meets (flip s) a b τ σ x ↔ Meets s b a σ τ x :=
  ⟨fun h => ⟨lands_flip h.two, lands_flip h.one, fun z hz => (h.same z hz).symm⟩,
    fun h => ⟨lands_flip' h.two, lands_flip' h.one, fun z hz => (h.same z hz).symm⟩⟩

/-! ### Stages -/

theorem _root_.IGBlueprint.Lib.N11_1FinStpDefs.Nice.generated {w : Word} (h : Nice k w a) : a.generated := N4_6Gen.generated_of_mem h.gen

theorem _root_.IGBlueprint.Lib.N11_1FinStpDefs.Nice.cont {w : Word} (h : Nice k w a) : Continuous a.η := h.gen.1.1.2.2

theorem _root_.IGBlueprint.Lib.N11_1FinStpDefs.Nice.contW {w : Word} (h : Nice k w a) : Continuous a.W := h.gen.1.1.1

theorem gen_im (h : a ∈ N4_6Gen.Gen) (u : ℝ≥0) : 0 ≤ (a.η u).im := by
  obtain ⟨-, h1, h2, -⟩ := N4_6Gen.generated_of_mem h
  rcases le_total (u : ℝ≥0∞) a.life with hu | hu
  · exact h1 u hu
  · rw [h2 u hu]
    rcases eq_or_ne a.life ⊤ with ht | ht
    · rw [ht] at hu
      exact absurd (top_le_iff.1 hu) ENNReal.coe_ne_top
    · exact h1 _ (ENNReal.coe_toNNReal ht).le

theorem _root_.IGBlueprint.Lib.N11_1FinStpDefs.Nice.im {w : Word} (h : Nice k w a) (u : ℝ≥0) : 0 ≤ (a.η u).im := gen_im h.gen u

theorem _root_.IGBlueprint.Lib.N11_1FinStpDefs.Nice.zero {w : Word} (h : Nice k w a) : a.η 0 = 0 := h.gen.2.1.1

theorem _root_.IGBlueprint.Lib.N11_1FinStpDefs.Nice.inj {w : Word} (h : Nice k w a) : InjOn a.η {u : ℝ≥0 | (u : ℝ≥0∞) < a.life} := h.simple.1

/-! ### The two forms of the comparison -/

theorem zero_mem (h : s.Ok k) : (0 : ℂ) ∈ s.dom := Or.inr ⟨0, h.zero, by simp⟩

theorem E_zero (h : s.Ok k) : s.E t 0 = 0 := by
  have := E_real (s := s) (t := t) 0
  rw [h.base t] at this
  simpa using this

theorem covers_of_follows (h : s.follows t a b) : Covers s t a b := by
  intro S hS ht
  obtain ⟨φ, -, h2, -, h4, h5⟩ := h S hS ht
  refine ⟨φ S, h4, fun u hu => ?_⟩
  obtain ⟨z, hz, h6, h7⟩ := h5 u hu
  exact ⟨z, hz, h6, h7 ▸ ⟨φ u, ⟨zero_le, h2.monotoneOn ⟨zero_le, hu⟩ ⟨zero_le, le_rfl⟩ hu⟩, rfl⟩⟩

theorem cont_lift {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {A : Set X} {K : Set Y} (hK : IsCompact K) {F : Y → Z} (hF : ContinuousOn F K) (hi : InjOn F K)
    {y : X → Y} (hy : MapsTo y A K) (hc : ContinuousOn (F ∘ y) A) : ContinuousOn y A := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosedEmbedding (K.domRestrict F) :=
    (continuousOn_iff_continuous_domRestrict.1 hF).isClosedEmbedding (injOn_iff_injective.1 hi)
  have h2 : Continuous (hy.restrict y A K) := h1.isInducing.continuous_iff.2 hc.domRestrict
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h2)

theorem follows_of_covers {w w' : Word} (h : s.Ok k) (ha : Nice k w a) (hb : Nice k w' b)
    (hc : Covers s t a b) : s.follows t a b := by
  intro S hS ht
  obtain ⟨r, hr, h1⟩ := hc S hS ht
  choose! z hzd hz1 hz2 using h1
  choose! φ hφ1 hφ2 using hz2
  obtain ⟨K, hK, hKd, hKt⟩ := exists_compact h (isCompact_Icc.image ha.cont) ht
  have hzK : MapsTo z (Icc 0 S) K := fun u hu => by
    obtain ⟨y, hy, hye⟩ := hKt ⟨u, hu, rfl⟩
    rwa [← injE h (hKd hy) (hzd u hu.2) (hye.trans (hz1 u hu.2).symm)]
  have c1 : ContinuousOn z (Icc 0 S) :=
    cont_lift hK ((contE (t := t) h).mono hKd) ((injE h).mono hKd) hzK
      (ha.cont.continuousOn.congr fun u hu => hz1 u hu.2)
  have hlt : ∀ v ∈ Icc 0 r, (v : ℝ≥0∞) < b.life := fun v hv =>
    lt_of_le_of_lt (by exact_mod_cast hv.2) hr
  have c2 : ContinuousOn φ (Icc 0 S) :=
    cont_lift (isCompact_Icc (a := 0) (b := r)) hb.cont.continuousOn (hb.inj.mono hlt) (fun u hu => hφ1 u hu.2)
      (((contE (t := !t) h).comp c1 fun u hu => hzd u hu.2).congr fun u hu => hφ2 u hu.2)
  have h0 : φ 0 = 0 := by
    have e1 : z 0 = 0 := injE h (hzd 0 zero_le) (zero_mem h) ((hz1 0 zero_le).trans (ha.zero.trans (E_zero h).symm))
    have e2 := hφ2 0 zero_le
    rw [e1, E_zero h, ← hb.zero] at e2
    exact hb.inj (hlt _ (hφ1 0 zero_le)) (hlt 0 ⟨le_rfl, zero_le⟩) e2
  have hi : InjOn φ (Icc 0 S) := fun u hu v hv huv => by
    have e1 : s.E (!t) (z u) = s.E (!t) (z v) := by rw [← hφ2 u hu.2, ← hφ2 v hv.2, huv]
    have e2 := injE h (hzd u hu.2) (hzd v hv.2) e1
    have hl : ∀ v ∈ Icc 0 S, (v : ℝ≥0∞) < a.life := fun v hv => lt_of_le_of_lt (by exact_mod_cast hv.2) hS
    exact ha.inj (hl u hu) (hl v hv) (by rw [← hz1 u hu.2, ← hz1 v hv.2, e2])
  have hm : StrictMonoOn φ (Icc 0 S) := by
    rcases c2.strictMonoOn_of_injOn_Icc' zero_le hi with hh | hh
    · exact hh
    · intro u hu v hv huv
      have h3 := hh ⟨le_rfl, zero_le⟩ hv (lt_of_le_of_lt zero_le huv)
      rw [h0] at h3
      exact absurd h3 (not_lt.2 zero_le)
  exact ⟨φ, h0, hm, c2, hlt _ (hφ1 S le_rfl), fun u hu => ⟨z u, hzd u hu, hz1 u hu, (hφ2 u hu).symm⟩⟩

/-! ### The image of the common domain -/

theorem exists_open (h : s.Ok k) (t : Bool) :
    ∃ O : Set ℂ, IsOpen O ∧ ∀ z : ℂ, 0 ≤ z.im → (z ∈ O ↔ z ∈ s.E t '' s.dom) := by
  refine ⟨interior {z | 0 ≤ z.im → z ∈ s.E t '' s.dom}, isOpen_interior, fun z hz =>
    ⟨fun hh => interior_subset hh hz, ?_⟩⟩
  rintro ⟨y, hy, rfl⟩
  obtain ⟨K, -, hK, U, hU, hUK⟩ := local_cover (t := t) h hy
  refine mem_interior_iff_mem_nhds.2 (mem_of_superset hU fun z hz hz0 => ?_)
  exact image_mono hK (hUK ⟨hz, hz0⟩)

/-- The landing time is the first hit of the complement of the first phase. -/
theorem _root_.IGBlueprint.Lib.N11_1FinStpDefs.Lands.hits {τ : ℝ≥0} {x : ℝ} (h : s.Ok k) (hl : Lands s t a τ x) :
    a.η τ ∈ s.E t '' s.dom ∧ a.η τ ∉ s.E t '' (first s).dom ∧ ∀ u < τ, a.η u ∈ s.E t '' (first s).dom := by
  have hx : (x : ℂ) ∈ s.dom := Or.inr ⟨x, hl.mem, rfl⟩
  have e : s.E t (x : ℂ) = a.η τ := (E_real x).trans hl.hit.symm
  refine ⟨⟨x, hx, e⟩, ?_, hl.before⟩
  rintro ⟨z, hz, hze⟩
  have e1 := injE h (first_dom hz) hx (hze.trans e.symm)
  subst e1
  rcases dom_cases hz with h0 | ⟨y, hy, hyx⟩
  · simp at h0
  · exact hl.far (by rwa [show x = y by exact_mod_cast hyx])

end IGBlueprint.Lib.N11_1FinStpBase
