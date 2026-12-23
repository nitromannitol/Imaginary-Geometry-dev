import IGBlueprint.Lib.N63_3FinDefs
import IGBlueprint.Lib.N63_1Fin

/-!
# Node 63.3: the bank of a clean host, and its visits to the fresh shores

`Ctx d`: the facts of 50.2 and 63.1 for one clean host (`ctx_host`). `foot_real`: the switch is a point of the line, on the side of the arm, before all
points of the fresh shores. `recordStep`: the bank visits the fresh shores in order, behind the switch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Host (resolved)
open IGBlueprint.Lib.N63_1Fin (Dep Shr Sit Arcs cor fr ft pos fr_iff ft_eq pos_ray)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_inj realPt_not_half closed_cases)

variable {d : Host} {s : Side}

/-- **One clean host**, with the results of 50.2 and 63.1. -/
structure Ctx (d : Host) : Prop where
  hK : narrow d.K
  hc : d.clean
  S : N50_2Fin.Site d
  R : resolved d
  X : Sit d
  A : Arcs d.K (depth d) (N63_1Fin.field d)
  two : ∀ s, N63_1Fin.twoShores d s

theorem ctx_host (I : Inp) : Every Ctx := by
  intro K z L R hK hR
  have hJ : Cln K z L R fun d => resolved d ∧ ∀ s, N63_1Fin.twoShores d s := by
    filter_upwards [N50_2Fin.resStep I K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR, N63_1Fin.sitStep I K z L R hK hR,
      N63_1Fin.arcsStep I K z L R hK hR, N63_1Fin.natStep I K z L R hK hR, N63_1Fin.oldStep I K z L R hK hR,
      N63_1Fin.folStep_of N50_2Fin.bandForm I K z L R hK hR] with h a b c e f g k i j hc
    exact ⟨a i j hc, N63_1Fin.two_of hc hK (b i j hc) (a i j hc) (c i j hc) (e i j hc) (f i j hc) (g i j hc) (k i j hc)⟩
  filter_upwards [hJ, N50_2Fin.siteStep I K z L R hK hR, N63_1Fin.sitStep I K z L R hK hR, N63_1Fin.arcsStep I K z L R hK hR]
    with h a b c e i j hc
  exact ⟨hK, hc, b i j hc, (a i j hc).1, c i j hc, e i j hc, (a i j hc).2⟩

namespace Ctx

variable (C : Ctx d)
include C

theorem dep : Dep (depth d) := N63_1Fin.depths C.R

theorem shr : Shr (common d) (depth d) := N63_1Fin.shr_of C.X C.hc C.R C.S

/-- The chosen first part of the bank. -/
theorem fol (s : Side) : follows d s (Classical.epsilon (follows d s)) := Classical.epsilon_spec (C.two s).1

theorem pre_finish (s : Side) : (pre d s).finish = N63_1Fin.attachment d s := (C.fol s).2.2.2.1

/-- The bank at the switch. -/
theorem qr_one (s : Side) : qr d s 1 = common d (foot d s) := by
  unfold qr
  rw [ite_eq_left le_rfl]
  show d.invC (pre d s).finish = _
  rw [C.pre_finish]; rfl

theorem foot_not (s e : Side) : foot d s ∉ fr (depth d) e := by
  intro h
  have he := C.dep
  by_cases hs : foot d s = pole
  · rw [hs] at h
    by_cases h1 : ft (depth d) e = pole
    · unfold fr at h; rw [ite_eq_left h1] at h; exact h
    · rw [N63_1Fin.fr_eq he h1] at h
      exact OnePoint.coe_ne_infty _ h.choose_spec.2
  · have h1 : foot d s = realPt (pos (depth d) s) := ft_eq hs
    rw [h1] at h
    obtain ⟨h2, h3⟩ := (fr_iff he).1 h
    have h4 := pos_ray he hs
    have h5 := pos_ray he h2
    rcases eq_or_ne e s with rfl | hne
    · exact lt_irrefl _ h3
    · have h6 : e = s.opp := by cases e <;> cases s <;> first | rfl | exact absurd rfl hne
      have h7 : e.sign = -s.sign := by rw [h6]; exact N63_1Fin.sign_opp s
      rw [h7] at h3 h5
      linarith

omit C in
theorem foot_cl (d : Host) (s : Side) : foot d s ∈ closure half := N63_1Fin.exch_cl (realPt_mem _)

/-- **The switch is on the line**, on the side of the arm. -/
theorem foot_real (hs : active d s) : ∃ p₁ ∈ s.ray, common d (foot d s) = realPt p₁ := by
  have he := C.dep
  have h := C.shr
  have hs' : ft (depth d) s ≠ pole := hs
  have h1 : foot d s = realPt (pos (depth d) s) := ft_eq hs
  set P := pos (depth d) s with hP
  have hss := N63_1Fin.sign_mul s
  let x₁ : ℝ := P + s.sign
  have hx₁ : realPt x₁ ∈ fr (depth d) s := (fr_iff he).2 ⟨hs', by
    show s.sign * P < s.sign * (P + s.sign); rw [mul_add, hss]; linarith⟩
  let B : Set ℝ := {x | s.sign * P < s.sign * x ∧ s.sign * x < s.sign * x₁}
  have hcl : P ∈ closure B := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨P + s.sign * min (ε/2) (1/2), ⟨?_, ?_⟩, ?_⟩
    · rw [mul_add, ← mul_assoc, hss, one_mul]
      have : 0 < min (ε/2) (1/2) := lt_min (by linarith) (by norm_num)
      linarith
    · show s.sign * (P + s.sign * min (ε/2) (1/2)) < s.sign * (P + s.sign)
      rw [mul_add, ← mul_assoc, hss, one_mul, mul_add, hss]
      have : min (ε/2) (1/2) ≤ 1/2 := min_le_right _ _
      linarith
    · rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_mul]
      have h2 : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
      have h3 : 0 < min (ε/2) (1/2) := lt_min (by linarith) (by norm_num)
      rw [h2, one_mul, abs_of_pos h3]
      exact (min_le_left _ _).trans_lt (by linarith)
  have hcr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have h2 : foot d s ∈ closure (realPt '' B) := by rw [h1]; exact image_closure_subset_closure_image hcr ⟨P, hcl, rfl⟩
  have h3 : common d (foot d s) ∈ closure (common d '' (realPt '' B)) :=
    ((h.inc.cont _ (foot_cl d s)).mono (by rintro _ ⟨x, -, rfl⟩; exact realPt_mem x)).mem_closure_image h2
  let c := s.sign * cor (common d) x₁
  have hcp : IsCompact (realPt '' {y | 0 ≤ s.sign * y ∧ s.sign * y ≤ c}) := by
    refine IsCompact.image ?_ hcr
    have h4 : {y : ℝ | 0 ≤ s.sign * y ∧ s.sign * y ≤ c} ⊆ Icc (-|c|) |c| := fun y hy => by
      have g := le_abs_self c
      obtain ⟨hy1, hy2⟩ := hy
      cases s <;> simp only [Side.sign] at hy1 hy2 <;> constructor <;> linarith
    refine isCompact_Icc.of_isClosed_subset ?_ h4
    have h6 : Continuous fun y : ℝ => s.sign * y := continuous_const.mul continuous_id
    exact (isClosed_le continuous_const h6).inter (isClosed_le h6 continuous_const)
  have h5 : common d '' (realPt '' B) ⊆ realPt '' {y | 0 ≤ s.sign * y ∧ s.sign * y ≤ c} := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hf : realPt x ∈ fr (depth d) s := (fr_iff he).2 ⟨hs', hx.1⟩
    refine ⟨cor (common d) x, ⟨?_, ?_⟩, (h.val hf).symm⟩
    · obtain ⟨y, hy, e1⟩ := h.maps he hf
      rw [h.val hf] at e1
      rw [← realPt_inj e1]; exact le_of_lt hy
    · have hm := h.mono (s := s) he
      obtain ⟨hx1, hx2⟩ := hx
      cases s
      · have := hm hx₁ hf (by simp only [Side.sign] at hx2; linarith)
        show (-1 : ℝ) * _ ≤ (-1) * _
        linarith
      · have := hm hf hx₁ (by simp only [Side.sign] at hx2; linarith)
        show (1 : ℝ) * _ ≤ 1 * _
        linarith
  obtain ⟨p₁, hp, e1⟩ := closure_minimal h5 hcp.isClosed h3
  refine ⟨p₁, lt_of_le_of_ne hp.1 fun h0 => ?_, e1.symm⟩
  have h6 : p₁ = 0 := by
    rcases mul_eq_zero.1 h0.symm with h7 | h7
    · cases s <;> norm_num [Side.sign] at h7
    · exact h7
  refine N63_1Fin.com_nz C.X C.R (foot_cl d s) ?_
  rw [← e1, h6]; exact N7_3Fin.realPt_zero

theorem record {T : ℝ} (hT : Fre d s T) : ∃ e : Side, ∃ p ∈ e.ray, ∃ p₁ : ℝ, qr d s T = realPt p ∧ qr d s 1 = realPt p₁ ∧ e.sign*p₁ < e.sign*p := by
  obtain ⟨hs, r, hr, rfl, e, he⟩ := hT
  have h := C.shr
  have hd := C.dep
  have he' : (finalArc d s).run r ∈ fr (depth d) e := he
  obtain ⟨x, hx⟩ : ∃ x, realPt x = (finalArc d s).run r := by
    by_cases h1 : ft (depth d) e = pole
    · unfold fr at he'; rw [ite_eq_left h1] at he'; exact absurd he' (notMem_empty _)
    · rw [N63_1Fin.fr_eq hd h1] at he'; exact ⟨_, he'.choose_spec.2⟩
  rw [← hx] at he'
  obtain ⟨p₁, -, h1⟩ := C.foot_real hs
  refine ⟨e, cor (common d) x, ?_, p₁, ?_, by rw [C.qr_one, h1], h.far hd he' (foot_cl d s) (C.foot_not s e) h1⟩
  · obtain ⟨y, hy, e1⟩ := h.maps hd he'
    rw [h.val he'] at e1
    rw [← realPt_inj e1]; exact hy
  · unfold qr
    rw [ite_eq_right (by linarith [hr.1]), add_sub_cancel_left, ← hx, h.val he']

end Ctx

/-- **The visits to the fresh shores are records.** -/
theorem recordStep : RecordStep := by
  intro I _ K z L R hK hR
  filter_upwards [ctx_host I K z L R hK hR] with h a i j hc s T hT
  exact (a i j hc).record hT

end IGBlueprint.Lib.N63_3Fin
