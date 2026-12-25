import MoT.S13GDef
import MoT.S13GM

/-!
# 13.G, part N: the gluing map

`known_cut`: in the known cut of a thick wedge almost every bead with its chord is a configuration of 12.2 with a removable chord. `glue`: any random
chain which is almost surely one bead, itself a configuration of 12.2 with the sides `S'`, is a Borel function of `S'` (12.E2), with the law of the wedge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal

namespace MoT.S13G

open MoT.Anc MoT.S13C0 MoT.Sk13

variable {γ x y : ℝ}

theorem exists_rule (hγ : γ ∈ Ioo 0 2) : ∃ R, Rule γ R := by
  obtain ⟨R, h1, h2, -⟩ := S13P2.recover hγ
  exact ⟨R, h1, h2⟩

theorem cut_fan (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) : cutWedge γ x y = decorate (rawWedge γ (x + y)) (fanLaw γ ![x, y]) := by
  rw [SRO4.fanLaw_one hγ hx hy]; rfl

theorem known_cut (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hk : γ ^ 2 / 2 < x + y)
    (hl : HasLawOn (cutWedge γ x y) (sides γ) ((auxLaw γ x).prod (auxLaw γ y))) (hm : CutMatches γ (cutWedge γ x y))
    {R : Measure ℂ → HField} (hR : Rule γ R) :
    ∀ᵐ r ∂cutWedge γ x y, ∃ (h : HField) (c : Curve) (ray : Measure ℝ) (seam : Measure ℂ), r = RawChain.single (h, fun _ => c) ∧ 0 < S13R1.sc γ h ∧
      Weldable γ R ⟨h, c, ray, seam⟩ ∧ LocRemHomeo IGBlueprint.H c.finiteTrace := by
  have hv := S13S2.pos2 hx hy
  have := (SRO4.fanLaw_spec hγ _ hv).2.1
  have h1 := one_bead (γ := γ) hk.le (bead_facts hγ hR.1 hR.2 hk.le hv)
  rw [← cut_fan hγ hx hy] at h1
  filter_upwards [h1, hm, tame_sides hγ hx hy hl] with r ⟨h, c, e, b1, b2, b3, b4⟩ ⟨⟨d, hd⟩, hM⟩ ⟨r1, r2, t1, t2, ht⟩
  have hc : c = fun _ => c 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hr : Labelled r := e ▸ labelled_single _
  have hs : ∀ s, sector γ (sideOf s) r = plainBeads γ (d s).out := fun s =>
    (sector_chain hr (sideOf s) fun j l h' c' e' => by
      rw [e] at e'
      obtain ⟨-, e2⟩ := single_eq e'
      obtain ⟨-, rfl⟩ := Prod.mk.inj e2
      exact b3 _).2 _ (hd s)
  have k0 := (Prod.mk.inj ht).1
  have k1 := (Prod.mk.inj ht).2
  have T : ∀ s, Tame γ (d s).out := fun s => by
    cases s
    · exact t1.congr (k0.symm.trans (hs .left))
    · exact t2.congr (k1.symm.trans (hs .right))
  have B := (b4 0).1
  rw [e, hc] at hd
  have A : ∀ s, Side1 γ h (c 0) s (d s) := fun s => ⟨B.good, hd s, T s⟩
  obtain ⟨ray, seam, hw⟩ := weld_of (R := R) (A .left) (A .right) (hM d (by rw [e, hc]; exact hd)).seam (B.dense .left) b1.1.chart b2 B.null
  exact ⟨h, c 0, ray, seam, by rw [e, ← hc], b1.2, hw, B.rem⟩

/-! ## The bead of the normal field -/

theorem beads_nn {h : HField} (h0 : 0 < S13R1.sc γ h) : plainBeads γ (RawChain.single (S13R1.nn γ h)) = plainBeads γ (RawChain.single h) := by
  have e : Bead.of γ (S13R1.nn γ h) = Bead.of γ h := by
    unfold S13R1.nn
    rw [ite_eq_left h0]
    exact ((S13P2.of_eq_iff _ _).2 ⟨_, h0, rfl⟩).symm
  unfold plainBeads
  congr 1
  funext i
  by_cases hi : i = 0
  · subst hi
    show some (_, Bead.of γ _) = some (_, Bead.of γ _)
    rw [e]
  · simp [RawChain.map, RawChain.single, hi]

/-- The field of the first entry. -/
def first (r : RawChain (Dec hWin 1)) : HField := fieldAt (forget r) 0

theorem measurable_first : Measurable first := (S04C2E.measurable_fieldAt 0).comp S13S2.measurable_forget

/-- **Gluing.** -/
theorem glue (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hk : γ ^ 2 / 2 < x + y)
    (hl : HasLawOn (cutWedge γ x y) (sides γ) ((auxLaw γ x).prod (auxLaw γ y))) (hm : CutMatches γ (cutWedge γ x y))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Chain (Bead γ) × Chain (Bead γ)} (hS : HasLawOn P S ((auxLaw γ x).prod (auxLaw γ y)))
    {U : Ω → Chain (Bead γ)}
    (hU : ∀ R, Rule γ R → ∀ᵐ ω ∂P, ∃ w : Weld, Weldable γ R w ∧ w.sides γ = S ω ∧ U ω = plainBeads γ (RawChain.single w.h)) :
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → Chain (Bead γ), Measurable f ∧ ((auxLaw γ x).prod (auxLaw γ y)).map f = wedge γ (x + y) ∧
      ∀ᵐ ω ∂P, U ω = f (S ω) := by
  obtain ⟨R, hR⟩ := exists_rule hγ
  have : StandardBorelSpace (Fin 1 → Curve) := inferInstance
  have : StandardBorelSpace (Option (ℝ × Dec hWin 1)) := Lib.N79_1Std.option_standard
  have : StandardBorelSpace (RawChain (Dec hWin 1)) := inferInstanceAs (StandardBorelSpace (ℕ → Option (ℝ × Dec hWin 1)))
  have : IsProbabilityMeasure (cutWedge γ x y) := by unfold cutWedge; infer_instance
  let G : Set (RawChain (Dec hWin 1)) := {r | ∃ (h : HField) (c : Curve) (ray : Measure ℝ) (seam : Measure ℂ), r = RawChain.single (h, fun _ => c) ∧
    0 < S13R1.sc γ h ∧ Weldable γ R ⟨h, c, ray, seam⟩ ∧ LocRemHomeo IGBlueprint.H c.finiteTrace}
  have hG : ∀ᵐ r ∂cutWedge γ x y, r ∈ G := known_cut hγ hx hy hk hl hm hR
  -- the same sides, the same field up to a dilation
  have key : ∀ (h : HField) (c : Curve) (ray : Measure ℝ) (seam : Measure ℂ), Weldable γ R ⟨h, c, ray, seam⟩ → LocRemHomeo IGBlueprint.H c.finiteTrace →
      ∀ w : Weld, Weldable γ R w → sides γ (RawChain.single (h, fun _ : Fin 1 => c)) = w.sides γ → ∃ a : ℝ, 0 < a ∧ w.h = S13R1.dl γ a h :=
    fun h c ray seam hw hc w hw' e => by
      obtain ⟨a, ⟨ha, e'⟩, -⟩ := S12E2.rigid hγ R ⟨h, c, ray, seam⟩ w hw hw' hc e
      exact ⟨a, ha, congrArg Weld.h e'⟩
  have hY : Measurable fun r : RawChain (Dec hWin 1) => S13R1.nn γ (first r) := (S13R1.measurable_nn γ).comp measurable_first
  have hd : ∀ r ∈ G, ∀ r' ∈ G, sides γ r = sides γ r' → S13R1.nn γ (first r) = S13R1.nn γ (first r') := by
    rintro _ ⟨h, c, ray, seam, rfl, -, hw, hc⟩ _ ⟨h', c', ray', seam', rfl, -, hw', -⟩ e
    obtain ⟨a, ha, e'⟩ := key h c ray seam hw hc ⟨h', c', ray', seam'⟩ hw' e
    show S13R1.nn γ h = S13R1.nn γ h'
    rw [show h' = _ from e', S13R1.nn_dl h ha]
  obtain ⟨f, hf, hfe⟩ := determine (keyed_pair hγ hx hy) hl hY.aemeasurable hG hd
  have hg : Measurable fun k : HField => plainBeads γ (RawChain.single k) := (measurable_plainBeads γ).comp RawChain.measurable_single
  have hF : Measurable fun s => plainBeads γ (RawChain.single (f s)) := hg.comp hf
  refine ⟨fun s => plainBeads γ (RawChain.single (f s)), hF, ?_, ?_⟩
  · rw [← hl.2, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hl.1]
    have h1 : (cutWedge γ x y).map ((fun s => plainBeads γ (RawChain.single (f s))) ∘ sides γ) = (cutWedge γ x y).map fun r => plainBeads γ (forget r) := by
      refine Measure.map_congr ?_
      filter_upwards [hG, hfe] with r hr e
      obtain ⟨h, c, ray, seam, rfl, h0, -, -⟩ := hr
      show plainBeads γ (RawChain.single (f _)) = _
      rw [e]
      refine (beads_nn h0).trans (congrArg _ (funext fun i => ?_))
      by_cases hi : i = 0
      · subst hi; rfl
      · simp [forget, RawChain.map, RawChain.single, hi]
    rw [h1]
    show _ = (rawWedge γ (x + y)).map (plainBeads γ)
    refine (Measure.map_map (measurable_plainBeads γ) S13S2.measurable_forget).symm.trans ?_
    congr 1
    show (((rawWedge γ (x + y)).prod _).map attach).map forget = _
    rw [Measure.map_map S13S2.measurable_forget S15O1.measurable_attach]
    have h2 : (forget ∘ attach : RawChain HField × (ℕ → Fin 1 → Curve) → RawChain HField) = Prod.fst := funext S13S2.forget_attach
    rw [h2, Measure.map_fst_prod, measure_univ, one_smul]
  · filter_upwards [pull (keyed_pair hγ hx hy) hl hS (hG.and hfe), hU R hR] with ω ⟨r, ⟨hr, e⟩, e1⟩ ⟨w, hw, e2, e3⟩
    obtain ⟨h, c, ray, seam, rfl, h0, hw0, hc⟩ := hr
    obtain ⟨a, ha, e4⟩ := key h c ray seam hw0 hc w hw (e1.trans e2.symm)
    rw [← e1, e, e3, e4]
    refine Eq.trans ?_ (beads_nn h0).symm
    have h5 : 0 < S13R1.sc γ (S13R1.dl γ a h) := (S13R1.sc_pos_dl h ha).2 h0
    rw [← beads_nn h5, S13R1.nn_dl h ha, beads_nn h0]

end MoT.S13G
