import IGBlueprint.Lib.N78_MucPkc
import IGBlueprint.Lib.N78_MucChb

/-!
# Node 78.1: `PocketAna`

`Pv`: the clauses of `PocketValueAt` on codes; `pv_of`, `of_pv`. **`pocketAna`**: the values read in the pockets form a projection of a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical
open QuantumZipper (H)
open IGBlueprint.E3 (HeldPath pocketWord pocketShift PocketTurn)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_eq)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk Rd Ze Lgp lgp_std rd_ex ze_ex lk_ex lk_meas read_ana)
open IGBlueprint.Lib.N78_Mhg
open IGBlueprint.Lib.N61_1 (wdil)

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {r : Bool}

/-- The value read in a pocket of the side `r`. -/
def Pva (p : PairParameters) (I : AnnularCut) (A : Curve) (r : Bool) (x : ℂ) (y : ℝ) : Prop :=
  ∃ D : Chamber, E3.Pocket I A r D ∧ ∃ τ : ℂ → ℝ, PocketTurn I D τ ∧
    ∃ ζ ∈ H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
      y = (pocketWord p r).mean p.q ζ + chi p.q * τ ζ - pocketShift p r + AnnularCut.γ p * I.edgeExt w

/-- Codes: the held line and the edge, `logPoint`; the chart, the chart in the plane, the turn, the point. -/
abbrev Vp := ((Pth × Edg) × (Lgp × Piece.PhiC)) × ((Maps × (Cf × Cr)) × HO)

def Pc (p : PairParameters) (I : AnnularCut) (A : Curve) (r : Bool) (x : ℂ) (y : ℝ) (c : Vp) : Prop :=
  let β := c.1.1.1; let E := c.1.1.2; let L := c.1.2.1; let f := c.2.1.1; let G := c.2.1.2.1; let τ := c.2.1.2.2; let ζ := c.2.2
  let m := I.modulus
  (Lk β A ∧ Pkb m A r (g1 false β) (g2 false β) f) ∧ (Rp f G ∧ PtE f G τ) ∧
    (value (rl L m (G ζ)) = x ∧ y = (pocketWord p r).mean p.q ζ.1 + chi p.q * τ ζ - pocketShift p r + AnnularCut.γ p * edx E m (G ζ))

def Pv (p : PairParameters) (I : AnnularCut) (A : Curve) (r : Bool) (x : ℂ) (y : ℝ) (c : Vp) : Prop :=
  Rdg I c.1.1.2 ∧ (Rd I c.1.2.1 ∧ Ze I c.1.2.2) ∧ Pc p I A r x y c

theorem word_dil (p : PairParameters) (r : Bool) (a : ℝ) : wdil a (pocketWord p r) = pocketWord p r := by
  cases r <;> exact ExtWangWuLevel.wdil_adjacent _ _ _

theorem pv_of (hI : I.marked) (o : HeldPath I A false) {x : ℂ} {y : ℝ} (h : Pva p I A r x y) : ∃ c, Pv p I A r x y c := by
  obtain ⟨A', o⟩ := o
  obtain ⟨D, hD, τ, hτ, ζ, hζ, w, hw, hx, hy⟩ := h
  have hnp : pole ∉ A.trace := (Root782.ordered_no_pole _ _ o).2
  obtain ⟨β, hβ⟩ := lk_ex (o.1 true).1 hnp
  obtain ⟨E, hE⟩ := rdg_ex hI
  obtain ⟨L, hL⟩ := rd_ex hI
  obtain ⟨Z, hZ⟩ := ze_ex hI
  have hP := pocket_iff'.1 hD
  have hs : D.U ⊆ I.strip := by
    obtain ⟨v, -, e⟩ := hP.1; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨f, f1, f2, f3⟩ := chart_code hP.2.1
  obtain ⟨d1, d2, d3⟩ := chart_facts hP.2.1 hs f2
  have hP' : PkF I A r (ch f) (ext f) := by rw [f1]; exact pk_dil one_pos (dil_one f2) hP
  have hk := (pk_iff hnp hβ r f).1 ⟨hP', f3⟩
  have f5 := hk.1.2
  obtain ⟨G, hG⟩ := rp_ex f5 d1.continuousOn
  have hcG : EqOn (localCoord (ext f)) (fx G) H := fun z hz => rp_lc hG hz
  have d1' : DifferentiableOn ℂ (fx G) H := d1.congr hcG.symm
  have d2' : InjOn (fx G) H := d2.congr hcG
  obtain ⟨T, hT⟩ := fx_ex hτ.1.1
  have ht : PtF I (ext f) (fx T) := pt_dil one_pos (dil_one f2) (fun z hz => by rw [hT z hz]; simp)
    (chart_facts hP.2.1 hs (F := D.chart) fun _ _ => rfl).1 (pt_iff.1 hτ)
  have hw' : G ⟨ζ, hζ⟩ = w := by
    have h1 := rp_iff.1 hG ζ hζ
    rw [f2 (half_pt hζ), ← hw, fx_mem G hζ] at h1
    exact (OnePoint.coe_injective h1).symm
  have hstr : w ∈ I.openStrip := by
    have := (d3 ζ hζ).1
    rwa [rp_lc hG hζ, fx_mem G hζ, hw'] at this
  refine ⟨(((β, E), (L, Z)), ((f, (G, T)), ⟨ζ, hζ⟩)), hE, ⟨hL, hZ⟩, ⟨hβ, hk⟩, ⟨hG, (pt_code f5 hG d1' d2').1 ht⟩, ?_, ?_⟩
  · show value (rl L I.modulus (G ⟨ζ, hζ⟩)) = x
    rw [hw', rl_eq hL hstr]; exact hx
  · show y = (pocketWord p r).mean p.q ζ + chi p.q * T ⟨ζ, hζ⟩ - pocketShift p r + AnnularCut.γ p * edx E I.modulus (G ⟨ζ, hζ⟩)
    rw [hw', edx_eq hE, ← fx_mem T hζ, hT ζ hζ]; exact hy

theorem of_pv (o : HeldPath I A false) {x : ℂ} {y : ℝ} {c : Vp} (h : Pv p I A r x y c) : Pva p I A r x y := by
  obtain ⟨A', o⟩ := o
  have hnp : pole ∉ A.trace := (Root782.ordered_no_pole _ _ o).2
  obtain ⟨⟨⟨β, E⟩, L, Z⟩, ⟨f, G, T⟩, ⟨ζ, hζ⟩⟩ := c
  obtain ⟨hE, ⟨hL, -⟩, ⟨hβ, hk⟩, ⟨hG, ht⟩, hx, hy⟩ := h
  dsimp only at hE hL hβ hk hG ht hx hy
  obtain ⟨hP, hS⟩ := (pk_iff (I := I) hnp hβ r f).2 hk
  have f5 := hk.1.2
  set D := ch f with hDd
  have hM : D.marked := hP.2.1
  have hs : D.U ⊆ I.strip := by
    obtain ⟨v, -, e⟩ := hP.1; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hcU : closure D.U ⊆ ext f '' closure half :=
    closure_minimal (image_mono subset_closure) (N79_1Rul.isCompact_half.image (N77_3Fin.ext_cont f)).isClosed
  have hfar : pole ∉ closure D.U := fun h => by obtain ⟨q, -, e⟩ := hcU h; exact fre_ne f5 q e
  obtain ⟨a, ha, he⟩ := exists_dil hM hfar hS
  have he' := dil_symm ha he
  obtain ⟨c1, c2, c3⟩ := chart_facts hM hs (F := D.chart) fun _ _ => rfl
  have hcG : EqOn (localCoord (ext f)) (fx G) H := fun z hz => rp_lc hG hz
  have e1 : ∀ z ∈ H, localCoord (ext f) z = localCoord D.chart (a * z) := fun z hz => lc_dil he hz
  have d1 : DifferentiableOn ℂ (localCoord (ext f)) H := (c1.comp (f := fun z : ℂ => (a : ℂ) * z) (by fun_prop) fun z hz => mulH ha hz).congr e1
  have ht' : PtF I (ext f) (fx T) := (pt_code f5 hG ht.1.1.1 ht.1.1.2).2 ht
  have hτ : PocketTurn I D fun z => fx T ((a⁻¹ : ℝ) * z) := pt_iff.2 (pt_dil (inv_pos.2 ha) he' (fun _ _ => rfl) d1 ht')
  have hstr : G ⟨ζ, hζ⟩ ∈ I.openStrip := by
    have := (c3 _ (mulH ha hζ)).1
    rwa [← e1 ζ hζ, rp_lc hG hζ, fx_mem G hζ] at this
  refine ⟨D, pocket_iff'.2 (pk_dil (inv_pos.2 ha) he' hP), _, hτ, a * ζ, mulH ha hζ, G ⟨ζ, hζ⟩, ?_, ?_, ?_⟩
  · have h1 := rp_iff.1 hG ζ hζ
    rw [he (half_pt hζ), Function.comp, PocketExist.dilation_pt, fx_mem G hζ] at h1
    exact h1.symm
  · rw [← rl_eq hL hstr]; exact hx
  · have e2 : ((a⁻¹ : ℝ) : ℂ) * (a * ζ) = ζ := by
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
    have e3 := N78_Mug.mean_dil p.q (pocketWord p r) ha hζ
    rw [word_dil] at e3
    show y = (pocketWord p r).mean p.q (a * ζ) + chi p.q * fx T (((a⁻¹ : ℝ) : ℂ) * (a * ζ)) - _ + _
    rw [e3, e2, fx_mem T hζ, ← edx_eq hE]; exact hy

theorem pc_meas {Ω : Type} [MeasurableSpace Ω] (p : PairParameters) (r : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {A : Ω → Curve} (hA : Measurable A)
    {x : Ω → ℂ} (hx : Measurable x) {y : Ω → ℝ} (hy : Measurable y) {c : Ω → Vp} (hc : Measurable c) : Measurable fun ω => Pc p (I ω) (A ω) r (x ω) (y ω) (c ω) := by
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have hβ : Measurable fun ω => (c ω).1.1.1 := hc.fst.fst.fst
  have hE : Measurable fun ω => (c ω).1.1.2 := hc.fst.fst.snd
  have hL : Measurable fun ω => (c ω).1.2.1 := hc.fst.snd.fst
  have hf : Measurable fun ω => (c ω).2.1.1 := hc.snd.fst.fst
  have hG : Measurable fun ω => (c ω).2.1.2.1 := hc.snd.fst.snd.fst
  have hT : Measurable fun ω => (c ω).2.1.2.2 := hc.snd.fst.snd.snd
  have hζ : Measurable fun ω => (c ω).2.2 := hc.snd.snd
  have hGz := cev2 hG hζ
  have b1 := ms (measurableSet_eq_fun (value_meas.comp (rl_meas hL hm hGz)) hx)
  have b2 := ms (measurableSet_eq_fun hy ((((mean_meas p.q (w := fun _ => pocketWord p r) measurable_const (hoval hζ) fun ω => (c ω).2.2.2).add
    ((cev2 hT hζ).const_mul (chi p.q))).sub_const (pocketShift p r)).add ((edx_meas hE hm hGz).const_mul (AnnularCut.γ p))))
  exact ((ms (lk_meas hβ hA)).and (pkb_meas hm hA r hβ hf)).and (((ms (rp_meas hf hG)).and (pte_meas hf hG hT)).and (b1.and b2))

theorem vp_std : StandardBorelSpace Vp := by
  have i4 : CompleteSpace Sph := complete_of_compact
  have i5 : StandardBorelSpace Maps := inferInstance
  have i6 : StandardBorelSpace Pth := inferInstance
  have j1 : StandardBorelSpace Edg := edg_std
  have j3 := lgp_std
  have j4 : StandardBorelSpace Piece.PhiC := inferInstance
  have j5 := cf_std
  have j6 := cr_std
  have j7 : StandardBorelSpace HO := inferInstance
  have k1 : StandardBorelSpace ((Pth × Edg) × (Lgp × Piece.PhiC)) := inferInstance
  have k2 : StandardBorelSpace ((Maps × (Cf × Cr)) × HO) := inferInstance
  exact inferInstance

theorem pva_ana (p : PairParameters) (r : Bool) : Ana fun z : ((AnnularCut × Curve) × ℂ) × ℝ =>
    (z.1.1.1.marked ∧ HeldPath z.1.1.1 z.1.1.2 false) ∧ Pva p z.1.1.1 z.1.1.2 r z.1.2 z.2 := by
  have i := vp_std
  have hI : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vp => w.1.1.1.1 := measurable_fst.fst.fst.fst
  have hA : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vp => w.1.1.1.2 := measurable_fst.fst.fst.snd
  have hx : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vp => w.1.1.2 := measurable_fst.fst.snd
  have hr : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vp => w.1.2 := measurable_fst.snd
  have hc : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vp => w.2 := measurable_snd
  have h1 := (rdg_ana marked_an).comp (f := fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vp => (w.1.1.1.1, w.2.1.1.2)) (hI.prodMk hc.fst.fst.snd)
  have h2 := (read_ana marked_an).comp (f := fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vp => (w.1.1.1.1, w.2.1.2.1, w.2.1.2.2))
    (hI.prodMk (hc.fst.snd.fst.prodMk hc.fst.snd.snd))
  have h3 := (held_ana false).comp (f := fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vp => w.1.1.1) measurable_fst.fst.fst
  have h4 := Ana.of_meas (pc_meas p r hI hA hx hr hc)
  have h6 : Ana fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vp => (w.1.1.1.1.marked ∧ HeldPath w.1.1.1.1 w.1.1.1.2 false) ∧ Pv p w.1.1.1.1 w.1.1.1.2 r w.1.1.2 w.1.2 w.2 :=
    (((h1.and h2).and h3).and h4).congr fun w =>
      ⟨fun ⟨⟨⟨⟨a, b⟩, _, d, e⟩, _, g⟩, k⟩ => ⟨⟨a, g⟩, b, ⟨d, e⟩, k⟩, fun ⟨⟨a, g⟩, b, ⟨d, e⟩, k⟩ => ⟨⟨⟨⟨a, b⟩, a, d, e⟩, a.2.2.2.1, g⟩, k⟩⟩
  refine h6.ex.congr fun z => ?_
  constructor
  · rintro ⟨c, ⟨a, b⟩, h⟩; exact ⟨⟨a, b⟩, of_pv b h⟩
  · rintro ⟨⟨a, b⟩, h⟩
    obtain ⟨c, hc⟩ := pv_of a b h
    exact ⟨c, ⟨a, b⟩, hc⟩

/-- **The values read in the pockets form a projection of a Borel set.** -/
theorem pocketAna (p : PairParameters) : PocketAna p := by
  refine (Ana.or (pva_ana p true) (pva_ana p false)).congr fun z => ?_
  constructor
  · rintro (⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩)
    · exact ⟨a, b, true, h⟩
    · exact ⟨a, b, false, h⟩
  · rintro ⟨a, b, r, h⟩
    cases r
    · exact .inr ⟨⟨a, b⟩, h⟩
    · exact .inl ⟨⟨a, b⟩, h⟩

end IGBlueprint.Lib.N78_Muc
