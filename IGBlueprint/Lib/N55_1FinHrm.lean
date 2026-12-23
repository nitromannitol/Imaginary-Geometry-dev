import IGBlueprint.Lib.N55_1FinCts
import IGBlueprint.Lib.N55_1FinVwA
import IGBlueprint.Lib.N42_4FinSec

/-!
# Node 55.1: the contacts of different sheets are null on the shores of each lens

`ext_lens`: the chart of a lens, read in the logarithmic plane, extends continuously to the closed half-plane, with the value infinity at the
two ends of the strip. `hn_ae`: the clause of 52.1 on harmonic measure, for the walls of the regular section. `bad_null`: hence the points of
the real line which a lens maps to a contact of two different sheets are null, and also after the inversion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N48_4Fin (Str real_mem)
open IGBlueprint.Lib.N29_5Fin (pk pk_mem pk_injective packed_eq unpk unpk_pk continuousOn_unpk isOpen_Diam Diam range_pk)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N29_12Fin (lf lf_deck)

variable {K : ℝ} {p : Seed} {a c : Passage} {l : Lens}

open Classical in
/-- The logarithmic plane in the sphere, from its packed form. -/
def Gl (y : Sph) : Sph := if y ∈ range packed then pt (unpack y) else pole

theorem Gl_packed (z : ℂ) : Gl (packed z) = pt z := by unfold Gl; rw [ite_eq_left ⟨z, rfl⟩, unpack_packed]

theorem Gl_cont : Continuous Gl := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ range packed
  · obtain ⟨z, rfl⟩ := hy
    have ho : pt '' Diam ∈ 𝓝 (packed z) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_Diam).mem_nhds ⟨pk z, pk_mem z, rfl⟩
    have h1 : ContinuousAt (fun y => pt (unpk (value y))) (packed z) :=
      OnePoint.continuous_coe.continuousAt.comp (ContinuousAt.comp (f := value) (g := unpk)
        (continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds (pk_mem z))) (WindSwap.continuousAt_value (OnePoint.coe_ne_infty _)))
    refine h1.congr ?_
    filter_upwards [ho]
    rintro _ ⟨w, hw, rfl⟩
    rw [← range_pk] at hw
    obtain ⟨z', rfl⟩ := hw
    exact (congrArg pt (unpk_pk z')).trans (Gl_packed z').symm
  · have h0 : Gl y = pole := ite_eq_right hy
    show Tendsto Gl (𝓝 y) (𝓝 (Gl y))
    rw [h0]
    refine (OnePoint.hasBasis_nhds_infty (X := ℂ)).tendsto_right_iff.2 fun C ⟨_, hC⟩ => ?_
    have hK : IsClosed (packed '' C) := (hC.image (OnePoint.continuous_coe.comp N29_5Fin.continuous_pk)).isClosed
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with y' hy'
    by_cases h : y' ∈ range packed
    · obtain ⟨z, rfl⟩ := h
      rw [Gl_packed]
      exact .inl ⟨z, fun hz => hy' ⟨z, hz, rfl⟩, rfl⟩
    · exact .inr (ite_eq_right h)

/-- **The lens in the logarithmic plane, up to the boundary.** -/
theorem ext_lens (hv : l.valid) : Extended (Gl ∘ l.chart) half (onSphere l.dom) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hm, hc, -⟩ := hv
  have he : EqOn (pt ∘ unpack ∘ l.chart) (Gl ∘ l.chart) half := fun x hx => by
    obtain ⟨z, -, e⟩ := hm hx
    show pt (unpack (l.chart x)) = Gl (l.chart x)
    rw [← e, Gl_packed, unpack_packed]
  refine ⟨⟨h1, h2, h3.congr he, h4.congr he.symm, fun z hz hn => ?_⟩, Gl_cont.comp_continuousOn hc⟩
  have h6 := h5 z hz (by rw [he hz]; exact hn)
  refine h6.congr_of_eventuallyEq ?_
  filter_upwards [(h1.1.preimage OnePoint.continuous_coe).mem_nhds hz] with w hw
  exact congrArg value (he hw).symm

theorem hn_congr {a b : Passage} (h : a.pos = b.pos) {E : Set ℂ} (ha : a.harmonicNull E) : b.harmonicNull E := by
  unfold Passage.harmonicNull Passage.above Passage.below at ha ⊢
  rwa [← h]

/-- The contacts of the walls with the walls of the next sheets. -/
def Q1 (a c : Passage) : Set ℂ := range c.pos ∩ range (deck 1 ∘ a.pos)
def Q2 (a c : Passage) : Set ℂ := range (deck (-1) ∘ c.pos) ∩ range a.pos

/-- **The contacts of different sheets have harmonic measure zero.** -/
theorem hn_ae (hp : p.sector K) (hr : period p.q / 2 < p.r) : ∀ᵐ x ∂wpField p.r,
    (wallLines p (walls p x)).2.harmonicNull (Q1 (wallLines p (walls p x)).1 (wallLines p (walls p x)).2) ∧
    (wallLines p (walls p x)).1.harmonicNull (Q2 (wallLines p (walls p x)).1 (wallLines p (walls p x)).2) := by
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  obtain ⟨Φ, S, F, hW⟩ := N54_3Fin.walls_step hg hk
  have := isProb_plaw hg
  filter_upwards [N40_3Fin.of_plaw hg (N52_1Fin.n52_1 p (plaw p) _ _ _ hg hk (N54_2Fin.frame_pair hg F (3*π/2) (π/2))), hW,
    N48_6Fin.shf_ae hp] with x h1 ⟨e1, e2⟩ h3
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := h3 m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw]
  have hS : ∀ (α : ℝ) (i n : ℤ), deck n ∘ (sheets p α (S α x.rep) i).pos = (sheets p α (S α x.rep) (i + n)).pos := fun α i n =>
    funext fun s => (lf_deck (p := p) i n s).symm
  have ha : (wallLines p (sectorWalls p (shift x.rep (m * p.r)))).1.pos = (sheets p (π/2) (S (π/2) x.rep) m).pos := by
    rw [b1.pos, show (wallLines p (sectorWalls p x.rep)).1.pos = (sheets p (π/2) (S (π/2) x.rep) 0).pos by rw [e1]; rfl, hS, zero_add]
  have hc : (wallLines p (sectorWalls p (shift x.rep (m * p.r)))).2.pos = (sheets p (3*π/2) (S (3*π/2) x.rep) m).pos := by
    rw [b2.pos, show (wallLines p (sectorWalls p x.rep)).2.pos = (sheets p (3*π/2) (S (3*π/2) x.rep) 0).pos by rw [e2]; rfl, hS, zero_add]
  rw [half_period] at hr
  have h2 := fun i : ℤ => h1 i (i + 1) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_one]
    linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  unfold Q1 Q2
  rw [ha, hc, hS, hS]
  constructor
  · exact hn_congr hc.symm (h2 m).1
  · have := (h2 (m + -1)).2.1
    rw [neg_add_cancel_right] at this
    exact hn_congr ha.symm this

/-- **The bad points of a lens are null.** -/
theorem bad_null (hi : l.incident a c) (h1 : c.harmonicNull (Q1 a c)) (h2 : a.harmonicNull (Q2 a c)) :
    volume {y : ℝ | ∃ x : ℝ, x ≠ 0 ∧ y = -x⁻¹ ∧ ∃ z ∈ Q1 a c ∪ Q2 a c, l.chart (realPt x) = packed z} = 0 := by
  have hE := ext_lens hi.1
  obtain ⟨z₀, -, h3⟩ := hi.2.1
  have h4 : points l.dom ⊆ a.above ∩ c.below := h3 ▸ connectedComponentIn_subset _ _
  have n1 := h1 _ _ hE (.inr (image_mono (h4.trans inter_subset_right)))
  have n2 := h2 _ _ hE (.inl (image_mono (h4.trans inter_subset_left)))
  have h5 : volume ({x : ℝ | x ≠ 0} ∩ ({x : ℝ | (Gl ∘ l.chart) (realPt x) ∈ pt '' Q1 a c} ∪ {x : ℝ | (Gl ∘ l.chart) (realPt x) ∈ pt '' Q2 a c})) = 0 :=
    measure_mono_null inter_subset_right (measure_union_null n1 n2)
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (f := fun x : ℝ => -x⁻¹)
    (fun x hx => ((differentiableAt_inv hx.1).neg).differentiableWithinAt) h5)
  rintro _ ⟨x, hx, rfl, z, hz, e⟩
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  have e' : (Gl ∘ l.chart) (realPt x) = pt z := by show Gl (l.chart (realPt x)) = _; rw [e, Gl_packed]
  exact hz.imp (fun h => ⟨z, h, e'.symm⟩) fun h => ⟨z, h, e'.symm⟩

end IGBlueprint.Lib.N55_1Fin
