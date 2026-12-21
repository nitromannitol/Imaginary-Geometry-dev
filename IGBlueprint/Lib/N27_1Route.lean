import IGBlueprint.S04Local
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N27_1Kernel
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N5_4
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.CurveBorel
import LQGMetric.Field.StandardBorelRange
import IGBlueprint.Lib.N2_9T

/-! Node 27.1 (board draft, igc-c2): the prelanding corridor decoder route for `WallTrial`, in
conditional form.

Layer 1 (`wallTrial_of_slices`): integrate positive conditional slices over the initial arc (the
paper's stop at the first exit from B(i,1/2)). The maximal ray starts at an interior point, so a
corridor (whose contacts map to the boundary of its window) can only be used after this conditioning.

Layer 2 (`positive_of_corridor`): in one slice, the field of the conditional law on the slit window
`V` is the GFF with harmonic mean `m`. A fitting, matched corridor (comparison from the proved n4_1 clause 2, which is word for word n25_6 clause 2) plus step decoders carrying
both prefix sequences through the countable cap cover (`positive_of_chain`) transfer positivity
from the chordal model `paired k w`.

`wallTrial_of_condRoute` combines the layers. It needs a Given kernel on all of `MaxPair`, which is not
standard Borel, so no general existence theorem supplies one. **The route in use is
`wallTrial_of_fieldRoute`.** It disintegrates only (field, prefix sequence), which is standard Borel, via
`condDistrib`, so the slicing (I-a) is automatic. Its hypotheses are the interface still to be supplied
(see DESIGN-27.1.md, I-b…I-f). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The law in `WallTrial k e J`. -/
abbrev wallLaw (k : ℝ) (e : Side) : Measure (MaxPair (around hWin Complex.I)) :=
  maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => e.sign * lam k)

/-- The event in `WallTrial k e J`. -/
def wallSet (k : ℝ) (e : Side) (J : Set ℝ) : Set (MaxPair (around hWin Complex.I)) :=
  {y | let b := Passage.ray hWin Complex.I y.1 k 0
    (Ray.rangeAt hWin Complex.I y.1 ⊆ Metric.ball 0 2) ∧
    (∃ s, Ray.fresh hWin Complex.I y.1 s) ∧
    ∃ x ∈ J, |x| < 2 ∧ Ray.lands hWin Complex.I y.1 (realPt x) ∧ b.wallGap k x (e.sign * lam k) e 0}

theorem wallTrial_iff {k : ℝ} {e : Side} {J : Set ℝ} :
    WallTrial k e J ↔ Positive (wallLaw k e) (wallSet k e J) := Iff.rfl

theorem obs_le_hWin {C : Corridor} {V : Window} (hfits : C.fits V) : C.obs ≤ hWin :=
  SetLike.coe_subset_coe.1 fun _ hz => hfits.2.2.1 (hfits.2.2.2.2.2.2.1 hz)

/-- **Layer 2, the corridor in one slice.** `L` is any law whose field `R`, restricted to a window `V`,
is the GFF with harmonic mean `m`. A corridor fitting `V` and matched to `w`, plus step decoders that
carry the prelanding prefixes of both `L` and the chordal model through the cap cover, transfer
positivity of a measurable path event from `paired k w` to `L`. -/
theorem positive_of_corridor {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω]
    {L : Measure Ω} {V : Window} {m : ℂ → ℝ} {R : Ω → Fld V} (hR : Measurable R)
    (hlaw : L.map R = gffLaw V m) (hharm : Harmonic (points V) m) {C : Corridor} {w : Word}
    (hfits : C.fits V) (hw : w.ordered) (hmatch : C.matched k w m)
    (hcoord : Measurable (coordField (U := V) C.obs C.f C.a (chi k)))
    {Φ₀ : Fld C.obs → Curve} {Φ : ℕ → Fld C.obs × Curve → Curve} (hΦ₀ : Measurable Φ₀)
    (hΦ : ∀ n, Measurable (Φ n)) {X₁ : Ω → ℕ → Curve} {X₂ : Curve × HField → ℕ → Curve}
    (h10 : ∀ᵐ x ∂L, X₁ x 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x)))
    (h1s : ∀ n, ∀ᵐ x ∂L, X₁ x (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), X₁ x n))
    (h20 : ∀ᵐ x ∂paired k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2))
    (h2s : ∀ n, ∀ᵐ x ∂paired k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n))
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hpos : 0 < paired k w (X₂ ⁻¹' B)) :
    Positive L (X₁ ⁻¹' B) := by
  have hcomp := (IGBlueprint.n4_1 k hk.1).2 C V w m hfits hw hharm hmatch
  have hres : Measurable (restrictField (U := hWin) C.obs) :=
    N25_2.measurable_restrictField (obs_le_hWin hfits)
  have hF₁ : Measurable fun x => coordField C.obs C.f C.a (chi k) (R x) := hcoord.comp hR
  have hF₂ : Measurable fun x : Curve × HField => restrictField C.obs x.2 :=
    hres.comp measurable_snd
  have e1 : L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) =
      (gffLaw V m).map (coordField C.obs C.f C.a (chi k)) := by
    rw [← hlaw, Measure.map_map hcoord hR]
    try rfl
  have e2 : (paired k w).map (fun x => restrictField C.obs x.2) =
      (w.field k).map (restrictField C.obs) := by
    rw [← N4_1.paired_snd' hk.1 hw, Measure.map_map hres measurable_snd]
    try rfl
  have hac : (paired k w).map (fun x => restrictField C.obs x.2) ≪
      L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) := by
    rw [e1, e2]
    exact hcomp.2
  exact positive_of_chain hΦ₀ hΦ hF₁.aemeasurable hF₂.aemeasurable h10 h1s h20 h2s hac hB hpos

theorem pos_of_positive {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    (h : Positive P E) : 0 < P E := by
  obtain ⟨D, -, hDE, hD⟩ := h
  exact hD.trans_le (measure_mono hDE)

/-- **Layer 1, integration over the initial arc.** If the maximal law disintegrates over a prefix
statistic `F` with kernel `K`, a positive-mass set `A` of prefixes has `K y E > 0` for a measurable
`E ⊆ wallSet`, then `WallTrial` holds. -/
theorem wallTrial_of_slices {k : ℝ} {e : Side} {J : Set ℝ} {Y : Type} [MeasurableSpace Y]
    {F : MaxPair (around hWin Complex.I) → Y} {K : Y → Measure (MaxPair (around hWin Complex.I))}
    (hG : Given (wallLaw k e) F id K) {A : Set Y} (hA : MeasurableSet A)
    (hApos : 0 < wallLaw k e (F ⁻¹' A)) {E : Set (MaxPair (around hWin Complex.I))}
    (hE : MeasurableSet E) (hEsub : E ⊆ wallSet k e J)
    (hK : ∀ᵐ y ∂(wallLaw k e).map F, y ∈ A → 0 < K y E) : WallTrial k e J := by
  rw [wallTrial_iff]
  exact N5_4.positive_mono (fun _ h => hEsub h.2) (positive_of_given hG hA hE hApos hK)

/-- **Corridor transfer with the chordal side under the coupled law.** As `positive_of_corridor`,
with the chordal prefix sequence defined on the coupled space `Stage × HField` (law `coupled k w`).
The chordal step identities of 4.6 (`N4_6.RestartInt`, from `ChordalStep.exists_restart_graph`) are
statements about the coupled stage at stops of its path, so no stage-from-path reconstruction is
needed. Only the field law enters the comparison (`N4_1.coupled_snd'`). -/
theorem positive_of_corridor_coupled {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω]
    {L : Measure Ω} {V : Window} {m : ℂ → ℝ} {R : Ω → Fld V} (hR : Measurable R)
    (hlaw : L.map R = gffLaw V m) (hharm : Harmonic (points V) m) {C : Corridor} {w : Word}
    (hfits : C.fits V) (hw : w.ordered) (hmatch : C.matched k w m)
    (hcoord : Measurable (coordField (U := V) C.obs C.f C.a (chi k)))
    {Φ₀ : Fld C.obs → Curve} {Φ : ℕ → Fld C.obs × Curve → Curve} (hΦ₀ : Measurable Φ₀)
    (hΦ : ∀ n, Measurable (Φ n)) {X₁ : Ω → ℕ → Curve} {X₂ : Stage × HField → ℕ → Curve}
    (h10 : ∀ᵐ x ∂L, X₁ x 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x)))
    (h1s : ∀ n, ∀ᵐ x ∂L, X₁ x (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), X₁ x n))
    (h20 : ∀ᵐ x ∂coupled k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2))
    (h2s : ∀ n, ∀ᵐ x ∂coupled k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n))
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hpos : 0 < coupled k w (X₂ ⁻¹' B)) :
    Positive L (X₁ ⁻¹' B) := by
  have hcomp := (IGBlueprint.n4_1 k hk.1).2 C V w m hfits hw hharm hmatch
  have hres : Measurable (restrictField (U := hWin) C.obs) :=
    N25_2.measurable_restrictField (obs_le_hWin hfits)
  have hF₁ : Measurable fun x => coordField C.obs C.f C.a (chi k) (R x) := hcoord.comp hR
  have hF₂ : Measurable fun x : Stage × HField => restrictField C.obs x.2 :=
    hres.comp measurable_snd
  have e1 : L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) =
      (gffLaw V m).map (coordField C.obs C.f C.a (chi k)) := by
    rw [← hlaw, Measure.map_map hcoord hR]
    try rfl
  have e2 : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) =
      (w.field k).map (restrictField C.obs) := by
    rw [← N4_1.coupled_snd' hk.1 hw, Measure.map_map hres measurable_snd]
    try rfl
  have hac : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) ≪
      L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) := by
    rw [e1, e2]
    exact hcomp.2
  exact positive_of_chain hΦ₀ hΦ hF₁.aemeasurable hF₂.aemeasurable h10 h1s h20 h2s hac hB hpos

/-- **Corridor transfer with a general decoded state** (for (G2-class)). As
`positive_of_corridor_coupled`, with the decoded state in any measurable space `Z`, for instance
`Curve × ℝ` (prefix, force angle). The force-angle class then selects the fixed graph at each stop.
`positive_of_chain` is already generic in `Z`. -/
theorem positive_of_corridor_coupled_state {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {Z : Type} [MeasurableSpace Z]
    {L : Measure Ω} {V : Window} {m : ℂ → ℝ} {R : Ω → Fld V} (hR : Measurable R)
    (hlaw : L.map R = gffLaw V m) (hharm : Harmonic (points V) m) {C : Corridor} {w : Word}
    (hfits : C.fits V) (hw : w.ordered) (hmatch : C.matched k w m)
    (hcoord : Measurable (coordField (U := V) C.obs C.f C.a (chi k)))
    {Φ₀ : Fld C.obs → Z} {Φ : ℕ → Fld C.obs × Z → Z} (hΦ₀ : Measurable Φ₀)
    (hΦ : ∀ n, Measurable (Φ n)) {X₁ : Ω → ℕ → Z} {X₂ : Stage × HField → ℕ → Z}
    (h10 : ∀ᵐ x ∂L, X₁ x 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x)))
    (h1s : ∀ n, ∀ᵐ x ∂L, X₁ x (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), X₁ x n))
    (h20 : ∀ᵐ x ∂coupled k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2))
    (h2s : ∀ n, ∀ᵐ x ∂coupled k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n))
    {B : Set (ℕ → Z)} (hB : MeasurableSet B) (hpos : 0 < coupled k w (X₂ ⁻¹' B)) :
    Positive L (X₁ ⁻¹' B) := by
  have hcomp := (IGBlueprint.n4_1 k hk.1).2 C V w m hfits hw hharm hmatch
  have hres : Measurable (restrictField (U := hWin) C.obs) :=
    N25_2.measurable_restrictField (obs_le_hWin hfits)
  have hF₁ : Measurable fun x => coordField C.obs C.f C.a (chi k) (R x) := hcoord.comp hR
  have hF₂ : Measurable fun x : Stage × HField => restrictField C.obs x.2 :=
    hres.comp measurable_snd
  have e1 : L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) =
      (gffLaw V m).map (coordField C.obs C.f C.a (chi k)) := by
    rw [← hlaw, Measure.map_map hcoord hR]
    try rfl
  have e2 : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) =
      (w.field k).map (restrictField C.obs) := by
    rw [← N4_1.coupled_snd' hk.1 hw, Measure.map_map hres measurable_snd]
    try rfl
  have hac : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) ≪
      L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) := by
    rw [e1, e2]
    exact hcomp.2
  exact positive_of_chain hΦ₀ hΦ hF₁.aemeasurable hF₂.aemeasurable h10 h1s h20 h2s hac hB hpos

/-- **Positivity test of 27.1 from the conditional corridor route** (layers 1 and 2 combined).
Per slice `y ∈ A`, the conditional law `K y` has the slit window `V y`, mean `m y`, field map `R y`
and corridor data. The prefix sequence `X` is measurable, and the path event `B` is the same for all
slices. -/
theorem wallTrial_of_condRoute {k : ℝ} (hk : flowing k) {e : Side} {J : Set ℝ}
    {Y : Type} [MeasurableSpace Y] {F : MaxPair (around hWin Complex.I) → Y}
    {K : Y → Measure (MaxPair (around hWin Complex.I))} (hG : Given (wallLaw k e) F id K)
    {A : Set Y} (hA : MeasurableSet A) (hApos : 0 < wallLaw k e (F ⁻¹' A))
    {X : MaxPair (around hWin Complex.I) → ℕ → Curve} (hX : Measurable X)
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hsub : X ⁻¹' B ⊆ wallSet k e J)
    (hslice : ∀ᵐ y ∂(wallLaw k e).map F, y ∈ A →
      ∃ (V : Window) (m : ℂ → ℝ) (R : MaxPair (around hWin Complex.I) → Fld V) (C : Corridor)
        (w : Word) (Φ₀ : Fld C.obs → Curve) (Φ : ℕ → Fld C.obs × Curve → Curve)
        (X₂ : Curve × HField → ℕ → Curve),
        Measurable R ∧ (K y).map R = gffLaw V m ∧ Harmonic (points V) m ∧ C.fits V ∧
        w.ordered ∧ C.matched k w m ∧ Measurable (coordField (U := V) C.obs C.f C.a (chi k)) ∧
        Measurable Φ₀ ∧ (∀ n, Measurable (Φ n)) ∧
        (∀ᵐ x ∂K y, X x 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x))) ∧
        (∀ n, ∀ᵐ x ∂K y, X x (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), X x n)) ∧
        (∀ᵐ x ∂paired k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2)) ∧
        (∀ n, ∀ᵐ x ∂paired k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n)) ∧
        0 < paired k w (X₂ ⁻¹' B)) :
    WallTrial k e J := by
  refine wallTrial_of_slices hG hA hApos (hX hB) hsub ?_
  filter_upwards [hslice] with y hy hyA
  obtain ⟨V, m, R, C, w, Φ₀, Φ, X₂, hR, hlaw, hharm, hfits, hw, hmatch, hcoord, hΦ₀, hΦ, h10, h1s,
    h20, h2s, hpos⟩ := hy hyA
  exact pos_of_positive (positive_of_corridor hk hR hlaw hharm hfits hw hmatch hcoord hΦ₀ hΦ
    h10 h1s h20 h2s hB hpos)

/-- **Positivity test with the slicing kernel for free (I-a removed).** Instead of disintegrating the
whole maximal pair (`Ray` is not standard Borel), disintegrate only (field, prefix sequence). That
codomain is standard Borel, so `condDistrib` supplies the kernel (`N21_2.given_condDistrib`). The
corridor route only uses the field and the prefix under the slice law. The slice data are required
for every Markov kernel of (field, prefix) given `F`, almost surely over the joint law at `y = F x₀`.
That is the form of the domain-Markov readers of H22 (`greenGiven_condDistrib_full`, which is a.e. in
the joint law). -/
theorem wallTrial_of_fieldRoute {k : ℝ} (hk : flowing k) {e : Side} {J : Set ℝ}
    (hP : IsProbabilityMeasure (wallLaw k e))
    {Y : Type} [MeasurableSpace Y] {F : MaxPair (around hWin Complex.I) → Y} (hF : Measurable F)
    {X : MaxPair (around hWin Complex.I) → ℕ → Curve} (hX : Measurable X)
    {A : Set Y} (hA : MeasurableSet A) (hApos : 0 < wallLaw k e (F ⁻¹' A))
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hsub : X ⁻¹' B ⊆ wallSet k e J)
    (hslice : ∀ K : Kernel Y (Fld (around hWin Complex.I) × (ℕ → Curve)), IsMarkovKernel K →
      Given (wallLaw k e) F (fun x => (x.2, X x)) K →
      ∀ᵐ x₀ ∂wallLaw k e, F x₀ ∈ A → let y := F x₀;
      ∃ (V : Window) (m : ℂ → ℝ) (R : Fld (around hWin Complex.I) × (ℕ → Curve) → Fld V)
        (C : Corridor) (w : Word) (Φ₀ : Fld C.obs → Curve) (Φ : ℕ → Fld C.obs × Curve → Curve)
        (X₂ : Curve × HField → ℕ → Curve),
        Measurable R ∧ (K y).map R = gffLaw V m ∧ Harmonic (points V) m ∧ C.fits V ∧
        w.ordered ∧ C.matched k w m ∧ Measurable (coordField (U := V) C.obs C.f C.a (chi k)) ∧
        Measurable Φ₀ ∧ (∀ n, Measurable (Φ n)) ∧
        (∀ᵐ x ∂K y, x.2 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x))) ∧
        (∀ n, ∀ᵐ x ∂K y, x.2 (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), x.2 n)) ∧
        (∀ᵐ x ∂paired k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2)) ∧
        (∀ n, ∀ᵐ x ∂paired k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n)) ∧
        0 < paired k w (X₂ ⁻¹' B)) :
    WallTrial k e J := by
  haveI := hP
  have hGm : Measurable fun x : MaxPair (around hWin Complex.I) => (x.2, X x) :=
    measurable_snd.prodMk hX
  have hGiv := N21_2.given_condDistrib (P := wallLaw k e) hF.aemeasurable hGm.aemeasurable
  have hB' : MeasurableSet ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B) :=
    measurable_snd hB
  set κ := condDistrib (fun x : MaxPair (around hWin Complex.I) => (x.2, X x)) F (wallLaw k e)
    with hκdef
  have hmeas : MeasurableSet {y | y ∈ A → 0 < κ y
      ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} := by
    have e : {y | y ∈ A → 0 < κ y
        ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} =
        Aᶜ ∪ {y | 0 < κ y ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} := by
      ext y
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact hA.compl.union (measurableSet_lt measurable_const (Kernel.measurable_coe κ hB'))
  have hpos := positive_of_given hGiv hA hB' hApos ?_
  · rw [wallTrial_iff]
    refine N5_4.positive_mono (fun x hx => ?_) hpos
    exact hsub hx.2
  rw [ae_map_iff hF.aemeasurable hmeas]
  filter_upwards [hslice κ (by rw [hκdef]; infer_instance) hGiv] with x₀ hy hyA
  obtain ⟨V, m, R, C, w, Φ₀, Φ, X₂, hR, hlaw, hharm, hfits, hw, hmatch, hcoord, hΦ₀, hΦ, h10, h1s,
    h20, h2s, hpos⟩ := hy hyA
  exact pos_of_positive (positive_of_corridor hk hR hlaw hharm hfits hw hmatch hcoord hΦ₀ hΦ
    (X₁ := fun x => x.2) h10 h1s h20 h2s hB hpos)

/-- **The field route with an almost sure decoder.** As `wallTrial_of_fieldRoute`, but the prefix
decoder `X` only has to land in `wallSet` almost surely on `X ⁻¹' B`. This is the form available when
`X` is the measurable version of `Ray.code` from `ProperGraph` (S22Data, a.e. recovery). -/
theorem wallTrial_of_fieldRoute_ae {k : ℝ} (hk : flowing k) {e : Side} {J : Set ℝ}
    (hP : IsProbabilityMeasure (wallLaw k e))
    {Y : Type} [MeasurableSpace Y] {F : MaxPair (around hWin Complex.I) → Y} (hF : Measurable F)
    {X : MaxPair (around hWin Complex.I) → ℕ → Curve} (hX : Measurable X)
    {A : Set Y} (hA : MeasurableSet A) (hApos : 0 < wallLaw k e (F ⁻¹' A))
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hsub : ∀ᵐ x ∂wallLaw k e, X x ∈ B → x ∈ wallSet k e J)
    (hslice : ∀ K : Kernel Y (Fld (around hWin Complex.I) × (ℕ → Curve)), IsMarkovKernel K →
      Given (wallLaw k e) F (fun x => (x.2, X x)) K →
      ∀ᵐ x₀ ∂wallLaw k e, F x₀ ∈ A → let y := F x₀;
      ∃ (V : Window) (m : ℂ → ℝ) (R : Fld (around hWin Complex.I) × (ℕ → Curve) → Fld V)
        (C : Corridor) (w : Word) (Φ₀ : Fld C.obs → Curve) (Φ : ℕ → Fld C.obs × Curve → Curve)
        (X₂ : Curve × HField → ℕ → Curve),
        Measurable R ∧ (K y).map R = gffLaw V m ∧ Harmonic (points V) m ∧ C.fits V ∧
        w.ordered ∧ C.matched k w m ∧ Measurable (coordField (U := V) C.obs C.f C.a (chi k)) ∧
        Measurable Φ₀ ∧ (∀ n, Measurable (Φ n)) ∧
        (∀ᵐ x ∂K y, x.2 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x))) ∧
        (∀ n, ∀ᵐ x ∂K y, x.2 (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), x.2 n)) ∧
        (∀ᵐ x ∂paired k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2)) ∧
        (∀ n, ∀ᵐ x ∂paired k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n)) ∧
        0 < paired k w (X₂ ⁻¹' B)) :
    WallTrial k e J := by
  haveI := hP
  have hGm : Measurable fun x : MaxPair (around hWin Complex.I) => (x.2, X x) :=
    measurable_snd.prodMk hX
  have hGiv := N21_2.given_condDistrib (P := wallLaw k e) hF.aemeasurable hGm.aemeasurable
  have hB' : MeasurableSet ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B) :=
    measurable_snd hB
  set κ := condDistrib (fun x : MaxPair (around hWin Complex.I) => (x.2, X x)) F (wallLaw k e)
    with hκdef
  have hmeas : MeasurableSet {y | y ∈ A → 0 < κ y
      ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} := by
    have e : {y | y ∈ A → 0 < κ y
        ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} =
        Aᶜ ∪ {y | 0 < κ y ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} := by
      ext y
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact hA.compl.union (measurableSet_lt measurable_const (Kernel.measurable_coe κ hB'))
  have hpos := positive_of_given hGiv hA hB' hApos ?_
  · rw [wallTrial_iff]
    refine N2_9.positive_mono_ae hpos ?_
    filter_upwards [hsub] with x hx hxE
    exact hx hxE.2
  rw [ae_map_iff hF.aemeasurable hmeas]
  filter_upwards [hslice κ (by rw [hκdef]; infer_instance) hGiv] with x₀ hy hyA
  obtain ⟨V, m, R, C, w, Φ₀, Φ, X₂, hR, hlaw, hharm, hfits, hw, hmatch, hcoord, hΦ₀, hΦ, h10, h1s,
    h20, h2s, hpos⟩ := hy hyA
  exact pos_of_positive (positive_of_corridor hk hR hlaw hharm hfits hw hmatch hcoord hΦ₀ hΦ
    (X₁ := fun x => x.2) h10 h1s h20 h2s hB hpos)

end IGBlueprint.Lib.N27_1
