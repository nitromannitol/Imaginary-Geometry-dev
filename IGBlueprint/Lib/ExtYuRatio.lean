import IGBlueprint.Lib.ExtZhanCode
import IGBlueprint.Lib.N7_2FinNrm

/-! # The side ratios determine the law of a chord that misses the open right ray

On a free chord `sideRatio c x y = g x / g y`, with `g` the inverse chart of the right ray normalized at `1`.
The ratios at rational points are a measurable `[0,1]`-valued code of the curve, and the mixed moments
determine the law of the code. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical unitInterval
open IGBlueprint.Lib.N3_2 IGBlueprint.Lib.ExtZhan

namespace IGBlueprint.Lib.ExtYuRatio

variable {c : Curve}

/-- The normalized inverse chart of the right ray at a real point. -/
def Jv (c : Curve) (y : ℝ) : ℝ := if Free c then Jr (incident c 1) y else 1

theorem Jv_rv (c : Curve) (q : QP) : Jv c (rv q) = Jc c q := rfl

theorem Jv_pos (c : Curve) {y : ℝ} (hy : 0 < y) : 0 < Jv c y := by
  rw [Jv]
  split_ifs with hc
  · exact (Jr_spec hc hc.spec hy).1
  · exact one_pos

theorem Jv_lt (hc : Free c) {x y : ℝ} (hx : 0 < x) (hxy : x < y) : Jv c x < Jv c y := by
  rw [Jv, Jv, if_pos hc, if_pos hc]
  exact Jr_mono hc hc.spec hx (hx.trans hxy) hxy

theorem Jv_one (hc : Free c) : Jv c 1 = 1 := by
  rw [Jv, if_pos hc]
  exact Jr_eq hc hc.spec one_pos (phr_one hc.spec)

theorem measurable_Jv {y : ℝ} (hy : 0 < y) : Measurable fun c => Jv c y := by
  refine measurable_of_Iic fun s => ?_
  have hm : Measurable fun c => (value (fillChart (wallChart .right c) (realPt s))).re :=
    Complex.measurable_re.comp (N1_1.measurable_value.comp (measurable_fill .right (realPt s)))
  have h1 : MeasurableSet {c : Curve | y ≤ (value (fillChart (wallChart .right c) (realPt s))).re} :=
    measurableSet_le measurable_const hm
  have h2 : (fun c => Jv c y) ⁻¹' Iic s =
      ({c | Free c} ∩ ({c | y ≤ (value (fillChart (wallChart .right c) (realPt s))).re} ∩
        {_c | 0 < s})) ∪ ({c | Free c}ᶜ ∩ {_c | 1 ≤ s}) := by
    ext c
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
    by_cases hc : Free c
    · have e : (value (fillChart (wallChart .right c) (realPt s))).re = phr (incident c 1) s := by
        rw [wall_eq (s := .right) hc.spec]; rfl
      rw [Jv, if_pos hc, e]
      constructor
      · intro h
        have hs := (Jr_spec hc hc.spec hy).1.trans_le h
        exact .inl ⟨hc, (Jr_le_iff hc hc.spec hy hs).1 h, hs⟩
      · rintro (⟨_, h, hs⟩ | ⟨h, _⟩)
        · exact (Jr_le_iff hc hc.spec hy hs).2 h
        · exact absurd hc h
    · rw [Jv, if_neg hc]
      exact ⟨fun h => .inr ⟨hc, h⟩, fun h => h.elim (fun h => absurd h.1 hc) fun h => h.2⟩
  rw [h2]
  exact (measurable_free.inter (h1.inter (.const _))).union (measurable_free.compl.inter (.const _))

/-- The inverse chart normalized at any point of the right ray. -/
theorem realInv_eq (hc : Free c) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (incident c y).realInv x = Jv c x / Jv c y := by
  have hp := hc.spec
  have hs : (incident c 1).side = .right := positive_side hp
  obtain ⟨h1, h2⟩ := Jr_spec hc hp hy
  obtain ⟨h3, h4⟩ := Jr_spec hc hp hx
  have e1 : (incident c 1).chart (realPt (Jr (incident c 1) y)) = realPt y := by
    rw [(phr_pos hp h1).2.1, h2]
  have e2 : (incident c 1).chart (realPt (Jr (incident c 1) x)) = realPt x := by
    rw [(phr_pos hp h3).2.1, h4]
  have e : (incident c 1).side.sign * Jr (incident c 1) y = Jr (incident c 1) y := by
    rw [hs]; simp [Side.sign]
  obtain ⟨q, hq, hE⟩ := N7_2Fin.exists_dil hp.1 (by rw [e]; exact h1) e1
  rw [e] at hE
  have hi := N9_8.incident_spec ⟨q, hq⟩
  rw [Jv, Jv, if_pos hc, if_pos hc]
  refine N6_6.realInv_of_chart hi.1 ?_
  rw [N6_6.ispec_chart_eq hi hq (N9_8.realPt_mem_closure_half _),
    hE (N9_8.realPt_mem_closure_half _)]
  simp only [N61_1.dilation_realPt]
  rw [mul_div_cancel₀ _ h1.ne', e2]

/-- **The side ratio of a free chord.** -/
theorem sideRatio_eq (hc : Free c) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    sideRatio c x y = Jv c x / Jv c y := by
  have h1 := Jv_pos c hx
  have h2 := Jv_pos c hy
  show |(incident c y).realInv x / (incident c y).realInv y| = _
  rw [realInv_eq hc hx hy, realInv_eq hc hy hy, div_self h2.ne', div_one, abs_of_pos (div_pos h1 h2)]

theorem aem_ratio_free {μ : Measure Curve} (hμ : ∀ᵐ c ∂μ, N3_2.Free c) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) : AEMeasurable (fun c => sideRatio c x y) μ :=
  ⟨fun c => Jv c x / Jv c y, (measurable_Jv hx).div (measurable_Jv hy),
    hμ.mono fun _ hc => sideRatio_eq hc hx hy⟩

/-- Ordered pairs of positive rationals. -/
abbrev Kq := {k : QP × QP // rv k.1 < rv k.2}

/-- The code of the curve by its rational ratios. -/
def Rc (c : Curve) (k : Kq) : I := projIcc 0 1 zero_le_one (Jv c (rv k.1.1) / Jv c (rv k.1.2))

theorem measurable_Rc : Measurable Rc :=
  measurable_pi_iff.2 fun k => continuous_projIcc.measurable.comp
    ((measurable_Jv (rv_pos k.1.1)).div (measurable_Jv (rv_pos k.1.2)))

theorem Rc_eq (hc : Free c) (k : Kq) :
    (Rc c k : ℝ) = Jv c (rv k.1.1) / Jv c (rv k.1.2) := by
  have h1 := Jv_pos c (rv_pos k.1.1)
  have h2 := Jv_pos c (rv_pos k.1.2)
  rw [Rc, projIcc_of_mem zero_le_one
    ⟨(div_pos h1 h2).le, ((div_lt_one h2).2 (Jv_lt hc (rv_pos _) k.2)).le⟩]

/-- The chart code read off the ratio code. -/
def Rd (G : Kq → I) (q : QP) : ℝ :=
  if h : rv q < rv q1 then G ⟨(q, q1), h⟩ else
    if h : rv q1 < rv q then ((G ⟨(q1, q), h⟩ : I) : ℝ)⁻¹ else 1

theorem measurable_Rd : Measurable Rd := by
  refine measurable_pi_iff.2 fun q => ?_
  unfold Rd
  split_ifs with h1 h2
  · exact measurable_subtype_coe.comp (measurable_pi_apply _)
  · exact (measurable_subtype_coe.comp (measurable_pi_apply _)).inv
  · exact measurable_const

theorem Rd_Rc (hc : Free c) : Rd (Rc c) = Jc c := by
  have h0 : Jv c (rv q1) = 1 := by rw [rv_q1, Jv_one hc]
  funext q
  rw [Rd]
  split_ifs with h1 h2
  · rw [Rc_eq hc, h0, div_one, Jv_rv]
  · rw [Rc_eq hc, h0, one_div, inv_inv, Jv_rv]
  · rw [← Jv_rv, le_antisymm (not_lt.1 h2) (not_lt.1 h1), h0]

theorem measurable_prod_crd {K : Type} (L : Multiset K) :
    Measurable fun y : K → I => (L.map fun k => (y k : ℝ)).prod := by
  induction L using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (measurable_subtype_coe.comp (measurable_pi_apply a)).mul ih

/-- A mixed moment of the code is a mixed moment of the side ratios. -/
theorem moment_eq {μ : Measure Curve} (hμ : ∀ᵐ c ∂μ, Free c) (l : List Kq) :
    ∫ y, ((l : Multiset Kq).map fun k => (y k : ℝ)).prod ∂(μ.map Rc) =
      ∫ c, ((l.map fun k => (rv k.1.1, rv k.1.2)).map fun p => sideRatio c p.1 p.2).prod ∂μ := by
  rw [integral_map measurable_Rc.aemeasurable (measurable_prod_crd _).aestronglyMeasurable]
  refine integral_congr_ae (hμ.mono fun c hc => ?_)
  simp only [Multiset.map_coe, Multiset.prod_coe, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [Rc_eq hc, Function.comp_apply, sideRatio_eq hc (rv_pos _) (rv_pos _)]

/-- **The mixed moments of the side ratios determine the law of a free chord.** -/
theorem law_eq_of_ratios {μ ν : Measure Curve} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ c ∂μ, N3_2.Free c) (hν : ∀ᵐ c ∂ν, N3_2.Free c)
    (h : ∀ l : List (ℝ × ℝ), (∀ p ∈ l, 0 < p.1 ∧ p.1 < p.2) →
      ∫ c, (l.map fun p => sideRatio c p.1 p.2).prod ∂μ =
        ∫ c, (l.map fun p => sideRatio c p.1 p.2).prod ∂ν) : μ = ν := by
  have key : μ.map Rc = ν.map Rc := by
    refine ext_of_moments fun L => ?_
    induction L using Quotient.inductionOn with
    | h l =>
      refine (moment_eq hμ l).trans (Eq.trans (h _ fun p hp => ?_) (moment_eq hν l).symm)
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
      exact ⟨rv_pos _, k.2⟩
  obtain ⟨D, hD, hDc⟩ := exists_code_decode
  have back : ∀ {ρ : Measure Curve}, (∀ᵐ c ∂ρ, Free c) → (ρ.map Rc).map (D ∘ Rd) = ρ := fun {ρ} hρ => by
    rw [Measure.map_map (hD.comp measurable_Rd) measurable_Rc]
    refine (Measure.map_congr (g := id) (hρ.mono fun c hc => ?_)).trans Measure.map_id
    simp only [Function.comp_apply, Rd_Rc hc, hDc c hc, id]
  rw [← back hμ, key, back hν]

end IGBlueprint.Lib.ExtYuRatio
