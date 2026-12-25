import MoT.SrfFan
import MoT.SrfCut
import MoT.SrfGroup

/-!
# The configurations of §12.2 (text "Comparison of two weldings")

Text: "A configuration for the following lemma consists of a simple proper chord in the closed half-plane from
zero to infinity with the side order and Jordan components just described, and a field with area on `ℍ`. We
require that the field be recovered from area in every marked dilation by the rule of Lemma 3.3, and that the
chord have zero area. Assume that the chord and the two real rays each carry a diffuse measure with full
support and finite initial lengths. The total lengths are either all infinite or all positive finite. At any
contacts of two of these arcs both measures give the contact set zero mass."

The arc measures are data: "We shall also use this setup when comparing with a candidate in a Jordan domain
whose outer measures are specified by the pieces. The comparison only requires the indicated properties, and
imposes no prior law on the candidate."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- A field on `ℍ`, a chord, a measure `ray` on the real line (the two real rays) and a measure `seam` on the
plane, carried by the chord. -/
structure Weld where
  h : HField
  c : Curve
  ray : Measure ℝ
  seam : Measure ℂ

/-- The configuration as a chain with one bead. -/
def Weld.raw (x : Weld) : RawChain (Dec hWin 1) := RawChain.single (x.h, fun _ => x.c)

/-- The part of a real ray at distances in `B` from `0`. -/
def raySet (s : Side) (B : Set ℝ) : Set ℝ := (fun x => s.sign * x) '' B

/-- The points of the plane under the bank points at distances `B` on the bank `t` of the chart `F`. -/
def bankImage (F : SphereMap) (t : Side) (B : Set ℝ) : Set ℂ :=
  pt ⁻¹' (F '' (realPt '' raySet t B))

/-- **A configuration of §12.2.** `R` is the rule which recovers a field from its area (Lemma 3.3). The bank
`s` of a component on the side `s` is its outer bank, the bank `s.opp` its inner one. -/
structure Weldable (γ : ℝ) (R : Measure ℂ → HField) (x : Weld) : Prop where
  /-- "a simple proper chord in the closed half-plane from zero to infinity" -/
  simple : x.c.Simple
  chord : halfChord x.c
  /-- "contacts on each real ray progress strictly outwards" -/
  order : ∀ s : Side, ∀ a ∈ s.ray, ∀ b ∈ s.ray, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    x.c.run t = realPt a → x.c.run u = realPt b → (t < u ↔ |a| < |b|)
  /-- each component is a piece of the left or of the right side: a domain between an arc of the chord and an
  interval of the ray, with two marks -/
  pieces : ∀ U, IsComp (half \ x.c.trace) U →
    ∃ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ => x.c) p ∧ p.U = U
  /-- areas on the components, and after a dilation, are the actual restrictions -/
  area : ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V hWin → ∀ B ⊆ points V, MeasurableSet B →
    qArea γ (chg γ V ψ x.h) B = qArea γ x.h (ψ '' B)
  /-- the field is recovered from area in every marked dilation -/
  recover : ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) x.h)) = chg γ hWin (mulChart a) x.h
  /-- the chord has zero area -/
  null : qArea γ x.h x.c.finiteTrace = 0
  /-- the measure on the chord: carried by it, without atoms, positive on arcs, finite on initial arcs -/
  seam_on : x.seam (pt ⁻¹' x.c.openTrace)ᶜ = 0
  seam_atom : ∀ z, x.seam {z} = 0
  seam_pos : ∀ t u : ℝ, 0 ≤ t → t < u → u ≤ 1 → 0 < x.seam (pt ⁻¹' (x.c.run '' Ioo t u))
  seam_fin : ∀ u < (1 : ℝ), x.seam (pt ⁻¹' (x.c.run '' Ioo 0 u)) < ⊤
  /-- the measures on the two rays -/
  ray_zero : x.ray {0} = 0
  ray_diffuse : diffuseSupport {0}ᶜ x.ray
  ray_fin : ∀ s a, x.ray (raySet s (Ioc 0 a)) < ⊤
  /-- "The total lengths are either all infinite or all positive finite." -/
  total : (x.seam univ = ⊤ ∧ ∀ s, x.ray (raySet s (Ioi 0)) = ⊤) ∨
    (x.seam univ < ⊤ ∧ ∀ s, x.ray (raySet s (Ioi 0)) < ⊤)
  /-- contacts of the chord with the rays have zero mass for both measures -/
  contact_ray : x.ray x.c.realTrace = 0
  contact_seam : x.seam {z | z.im = 0} = 0
  /-- the ordinary banks of the components are the restrictions of the arc measures -/
  outer : ∀ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ => x.c) p →
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bankLen γ (chg γ hWin (localCoord p.F) x.h) s B =
        x.ray {v | (v : ℂ) ∈ bankImage p.F s B}
  inner : ∀ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ => x.c) p →
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bankLen γ (chg γ hWin (localCoord p.F) x.h) s.opp B = x.seam (bankImage p.F s.opp B)

/-- The two ordered chains of marked fields. Areas and ordinary banks are functions of the fields. -/
def Weld.sides (γ : ℝ) (x : Weld) : Chain (Bead γ) × Chain (Bead γ) :=
  (sector γ 0 x.raw, sector γ 1 x.raw)

/-- The configuration in the chart `z ↦ a z`: the field changes with `Q log a`, the curve and the measures are
carried back. -/
def Weld.dilate (γ a : ℝ) (x : Weld) : Weld where
  h := chg γ hWin (mulChart a) x.h
  c := x.c.map (atInfinity (mulChart (a : ℂ)⁻¹))
  ray := x.ray.map fun v => a⁻¹ * v
  seam := x.seam.map fun z => (a : ℂ)⁻¹ * z

/-- The normalization of the text: "Fixing outer length one on `[0,1]` in the infinite case, or half the right
exterior total on `[0,1]` in the finite case". -/
def Weld.normalized (x : Weld) : Prop :=
  (x.ray (Ioi 0) = ⊤ ∧ x.ray (Ioc 0 1) = 1) ∨
    (x.ray (Ioi 0) < ⊤ ∧ 2 * x.ray (Ioc 0 1) = x.ray (Ioi 0))

/-! ## Tests -/

theorem Weld.dilate_raw (γ a : ℝ) (x : Weld) :
    (x.dilate γ a).raw = RawChain.single (mulDec γ (a : ℂ) (x.h, fun _ => x.c)) := rfl

/-- A dilated configuration is the same bead with a curve. -/
theorem Weld.dilate_bead (γ : ℝ) {a : ℝ} (ha : 0 < a) (x : Weld) :
    DBead.mk γ ((x.dilate γ a).h, fun _ : Fin 1 => (x.dilate γ a).c) =
      DBead.mk γ (x.h, fun _ : Fin 1 => x.c) :=
  (DBead.mk_eq_iff γ _ _).2 ((sameDisk_equivalence γ 1).symm ⟨a, ha, rfl⟩)

/-- In a normalized configuration no other dilation is normalized: the dilation in 12.2 is determined by the
normalization. -/
theorem Weld.normalized_dilate {γ : ℝ} {R : Measure ℂ → HField} {x : Weld} (hx : Weldable γ R x)
    (hn : x.normalized) {a : ℝ} (ha : 0 < a) (hd : (x.dilate γ a).normalized) : a = 1 := by
  have hm : Measurable fun v : ℝ => a⁻¹ * v := measurable_const_mul _
  have h1 : (x.dilate γ a).ray (Ioi 0) = x.ray (Ioi 0) := by
    show (x.ray.map _) (Ioi 0) = _
    rw [Measure.map_apply hm measurableSet_Ioi]
    congr 1; ext v; simp [ha]
  have h2 : (x.dilate γ a).ray (Ioc 0 1) = x.ray (Ioc 0 a) := by
    show (x.ray.map _) (Ioc 0 1) = _
    rw [Measure.map_apply hm measurableSet_Ioc]
    congr 1; ext v
    simp only [mem_preimage, mem_Ioc, inv_mul_le_iff₀ ha, mul_one]
    refine and_congr_left fun _ => ?_
    simp [ha]
  have hfin : ∀ b, x.ray (Ioc 0 b) < ⊤ := fun b => by
    have := hx.ray_fin .right b
    simpa [raySet, Side.sign] using this
  have he : x.ray (Ioc 0 a) = x.ray (Ioc 0 1) := by
    unfold Weld.normalized at hn hd
    rw [h1, h2] at hd
    rcases hn with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hd with ⟨p', q'⟩ | ⟨p', q'⟩
    · rw [q, q']
    · exact absurd p p'.ne
    · exact absurd p' p.ne
    · exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 (q'.trans q.symm)
  by_contra hne
  have key : ∀ u v : ℝ, 0 < u → u < v → x.ray (Ioc 0 u) ≠ x.ray (Ioc 0 v) := by
    intro u v hu huv h
    have h3 : 0 < x.ray (Ioo u v) :=
      hx.ray_diffuse.2 _ (fun z hz => (hu.trans hz.1).ne') isOpen_Ioo (nonempty_Ioo.2 huv)
    have h4 : x.ray (Ioc 0 u) + x.ray (Ioo u v) ≤ x.ray (Ioc 0 v) := by
      rw [← measure_union (disjoint_left.2 fun z hz hz' => absurd hz.2 (not_le.2 hz'.1)) measurableSet_Ioo]
      exact measure_mono (union_subset (Ioc_subset_Ioc_right huv.le)
        fun z hz => ⟨hu.trans hz.1, hz.2.le⟩)
    rw [← h] at h4
    exact absurd h4 (not_le.2 (ENNReal.lt_add_right (hfin u).ne h3.ne'))
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a 1 ha h he
  · exact key 1 a one_pos h he.symm

end MoT.Anc
