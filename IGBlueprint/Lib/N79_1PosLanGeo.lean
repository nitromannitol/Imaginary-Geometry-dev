import IGBlueprint.Lib.N79_1PosPts
import IGBlueprint.Lib.N79_1PosLanCht
import IGBlueprint.Lib.N77_3FinFac

/-!
# Step 1a of 79.1, `LandStep`: the band and the boundary of its chart

`closure_band`: the closed band. `Cht`: the chart of a tube is injective up to the boundary (`Cht.inj`), and the real line runs down the
edge of the band to the right of 0 and up to the left of 0 (`Cht.right`, `Cht.left`): the direction comes from the argument at 0.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem)
open IGBlueprint.Lib.N79_1Cross (continuous_pt pt_injective value_pt pt_ne)
open IGBlueprint.Lib.N7_3Fin (realPt_not_half realPt_mem realPt_inj)

variable {I : AnnularCut} {m : Bool → ℝ} {j : Bool} {η δ : ℝ} {w z : ℂ}

local notation "band" => N79_1Pos.band

/-- Height over the middle line. -/
def hg (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (w : ℂ) : ℝ := w.im - (mark I j + m j * w.re)

theorem hg_cont : Continuous (hg I m j) := by unfold hg; fun_prop

theorem mem_band : w ∈ band I m j δ ↔ w.re ∈ Ioo 0 I.modulus ∧ |hg I m j w| < δ * I.modulus := Iff.rfl

theorem goal_eq' : goal I m j = mark I j + m j * I.modulus := rfl

/-- The closed band. -/
def cban (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (δ : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 I.modulus ∧ |hg I m j w| ≤ δ * I.modulus}

theorem band_sub : band I m j δ ⊆ cban I m j δ := fun _ h => ⟨Ioo_subset_Icc_self h.1, (mem_band.1 h).2.le⟩

theorem band_mono (hI : 0 < I.modulus) {δ' : ℝ} (h : δ ≤ δ') : band I m j δ ⊆ band I m j δ' := fun _ hw =>
  ⟨hw.1, (mem_band.1 hw).2.trans_le (mul_le_mul_of_nonneg_right h hI.le)⟩

theorem hg_comb (a b : ℝ) (hab : a + b = 1) : hg I m j (a • w + b • z) = a * hg I m j w + b * hg I m j z := by
  unfold hg
  simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  linear_combination (mark I j) * hab

theorem band_open : IsOpen (band I m j δ) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt hg_cont.abs continuous_const)

theorem band_convex : Convex ℝ (band I m j δ) := by
  intro w hw z hz a b ha hb hab
  refine ⟨?_, ?_⟩
  · have := (convex_Ioo (0 : ℝ) I.modulus) hw.1 hz.1 ha hb hab
    simpa using this
  · show |hg I m j _| < _
    have := (convex_Ioo (-(δ * I.modulus)) (δ * I.modulus)) (abs_lt.1 (mem_band.1 hw).2) (abs_lt.1 (mem_band.1 hz).2) ha hb hab
    rw [hg_comb a b hab]
    exact abs_lt.2 this

theorem cban_compact : IsCompact (cban I m j δ) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_le hg_cont.abs continuous_const)
  · refine (isBounded_iff_forall_norm_le.2 ⟨I.modulus + (|mark I j| + |m j| * I.modulus + δ * I.modulus), fun w hw => ?_⟩)
    refine (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg hw.1.1]; exact hw.1.2
    · have h1 : w.im = mark I j + m j * w.re + hg I m j w := by unfold hg; ring
      rw [h1]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) hw.2)
      rw [abs_mul, abs_of_nonneg hw.1.1]
      exact mul_le_mul_of_nonneg_left hw.1.2 (abs_nonneg _)

theorem band_bdd : Bornology.IsBounded (band I m j δ) := cban_compact.isBounded.subset band_sub

/-- **The closed band.** -/
theorem closure_band (hI : 0 < I.modulus) (hδ : 0 < δ) : closure (pt '' band I m j δ) = pt '' cban I m j δ := by
  have hp : 0 < δ * I.modulus := mul_pos hδ hI
  refine subset_antisymm (closure_minimal (image_mono band_sub) (cban_compact.image continuous_pt).isClosed) ?_
  rintro _ ⟨w, hw, rfl⟩
  refine image_closure_subset_closure_image continuous_pt ⟨w, ?_, rfl⟩
  set c : ℂ := ((I.modulus / 2 : ℝ) : ℂ) + ((mark I j + m j * (I.modulus / 2) : ℝ) : ℂ) * Complex.I with hc
  have hcr : c.re = I.modulus / 2 := by simp [hc]
  have hcg : hg I m j c = 0 := by unfold hg; rw [hcr]; simp [hc]
  have ht : Tendsto (fun t : ℝ => (1 - t) • w + t • c) (𝓝[>] 0) (𝓝 w) := by
    have h1 : Continuous fun t : ℝ => (1 - t) • w + t • c := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine ⟨?_, ?_⟩
  · have e : ((1 - t) • w + t • c).re = (1 - t) * w.re + t * (I.modulus / 2) := by simp [hcr]
    show _ ∈ Ioo _ _
    rw [e]
    have h1 := hw.1.1
    have h2 := hw.1.2
    have h3 : 0 < 1 - t := by linarith [ht.2]
    constructor
    · nlinarith [mul_nonneg h3.le h1, mul_pos ht.1 hI]
    · nlinarith [mul_le_mul_of_nonneg_left h2 h3.le, mul_pos ht.1 hI]
  · show |hg I m j _| < _
    rw [hg_comb _ _ (by ring), hcg, mul_zero, add_zero, abs_mul, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
    nlinarith [hw.2, ht.1, ht.2]

/-! ### The chart -/

/-- The chart of the band of half width `δ`. -/
structure Cht (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (δ : ℝ) (f : SphereMap) : Prop where
  mod : 0 < I.modulus
  pos : 0 < δ
  chart : ChordChart f (pt '' band I m j δ) (pt (mark I j * Complex.I)) (pt ((I.modulus : ℂ) + goal I m j * Complex.I))

namespace Cht

variable {f : SphereMap} (h : Cht I m j δ f)
include h

theorem width : 0 < δ * I.modulus := mul_pos h.pos h.mod

theorem inj : InjOn f (closure half) := by
  refine inj_ext h.chart ?_ band_convex band_bdd fun w hw => hw.1.1
  rintro ⟨w, hw, e⟩
  rw [pt_injective e] at hw
  have := hw.1.2
  simp at this

theorem maps {x : Sph} (hx : x ∈ closure half) : ∃ w ∈ cban I m j δ, f x = pt w := by
  have h1 : f x ∈ closure (f '' half) := h.chart.1.2.image_closure ⟨x, hx, rfl⟩
  rw [h.chart.1.1.2.2.1.image_eq, closure_band h.mod h.pos] at h1
  obtain ⟨w, hw, e⟩ := h1
  exact ⟨w, hw, e.symm⟩

/-- Boundary points go to the edge of the band. -/
theorem edge (x : ℝ) : ∃ w ∈ cban I m j δ, f (realPt x) = pt w ∧ w ∉ band I m j δ := by
  obtain ⟨w, hw, e⟩ := h.maps (realPt_mem x)
  refine ⟨w, hw, e, fun hn => ?_⟩
  exact N77_3Fin.Sup.ext_out h.chart.1 (realPt_mem x) (realPt_not_half x) (by rw [e]; exact ⟨w, hn, rfl⟩)

/-- Height of the boundary value over the middle line. -/
theorem ht_cont : Continuous fun x : ℝ => hg I m j (value (f (realPt x))) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨w, -, e⟩ := h.maps (realPt_mem x)
  have h1 : ContinuousAt (fun x : ℝ => f (realPt x)) x := by
    have h2 : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    exact ((h.chart.1.2 _ (realPt_mem x)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2.tendsto x, .of_forall fun y => realPt_mem y⟩))
  exact hg_cont.continuousAt.comp (ContinuousAt.comp (g := value) (N4_5.continuousAt_value (by rw [e]; exact pt_ne w)) h1)

theorem ht_ne {x : ℝ} (hx : x ≠ 0) : hg I m j (value (f (realPt x))) ≠ 0 := by
  obtain ⟨w, hw, e, hn⟩ := h.edge x
  rw [e, value_pt]
  intro h0
  have h1 : w.im = mark I j + m j * w.re := by unfold hg at h0; linarith
  have h2 : w.re = 0 ∨ w.re = I.modulus := by
    by_contra hc
    push Not at hc
    exact hn ⟨⟨lt_of_le_of_ne hw.1.1 hc.1.symm, lt_of_le_of_ne hw.1.2 hc.2⟩, by show |hg I m j w| < _; rw [h0, abs_zero]; exact h.width⟩
  rcases h2 with h2 | h2
  · have h3 : f (realPt x) = f (pt 0) := by
      rw [e, h.chart.2.1]; congr 1
      apply Complex.ext <;> simp [h1, h2]
    have h4 := h.inj (realPt_mem x) pt_zero_mem h3
    exact hx (by have := pt_injective h4; exact_mod_cast this)
  · have h3 : f (realPt x) = f pole := by
      rw [e, h.chart.2.2]; congr 1
      apply Complex.ext <;> simp [h1, h2, goal_eq']
    exact OnePoint.coe_ne_infty _ (h.inj (realPt_mem x) pole_mem h3)

end Cht

end IGBlueprint.Lib.N79_1PosLan
