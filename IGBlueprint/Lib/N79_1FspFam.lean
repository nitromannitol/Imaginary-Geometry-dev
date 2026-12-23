import IGBlueprint.Lib.N79_1FsvTxt
import IGBlueprint.Lib.N79_1FogeoSmp
import IGBlueprint.Lib.N79_1FobTop
import IGBlueprint.Lib.N79_1ForGen
import IGBlueprint.Lib.N29_8FinOne
import IGBlueprint.Lib.N30_4FinAsm
import IGBlueprint.Lib.N37_2FinTip
import IGBlueprint.Lib.N38_6FinFresh

/-!
# Node 79.1, second line: `PlaneStep`, part 1: the two lines as a conical family

`srv`: the survey of the two rays from 0 with the angles `0` and `d/σ`. `exists_family`: the sample `wpField` carries this family, and its rays are the aligned lifts of `one` and `two`.
`Pt`: what is used of almost every sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N25_1Fin (Rg)

/-- The survey of the two lines. -/
def srv (p : PairParameters) : Survey 2 := ⟨.plane (ps p).r, ps p, fun _ => 0, ![0, p.d / (ps p).σ]⟩

theorem r_eq {p : PairParameters} (hp : p.good) : (ps p).r = p.r := by
  have hl : lam p.q ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)).ne'
  change (p.left + p.right + 2 + 2) * lam p.q = p.r
  unfold PairParameters.left PairParameters.right
  field_simp; ring

theorem s_pos {p : PairParameters} (hp : p.good) : 0 < (ps p).σ := N43_1Fin.chi_pos hp.1

theorem conical (p : PairParameters) (hp : p.good) : (srv p).conical := by
  have hσ := s_pos hp
  refine ⟨fun _ => rfl, 0, p.d / (ps p).σ, le_rfl, div_pos hp.2.1 hσ, ?_, ?_⟩
  · show p.d / (ps p).σ < (ps p).r / (ps p).σ
    rw [r_eq hp]; exact div_lt_div_of_pos_right hp.2.2 hσ
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [srv]

variable {p : PairParameters}

/-- A family over the law of the field is a family over the sample. -/
theorem sample_pull {q : Seed} (hq : q.good) {θ : ℝ} {S : PlaneField → Ray} (hSm : Measurable S) (h : RaySample (.plane q.r) q (plaw q) 0 θ id S) :
    RaySample (.plane q.r) q (wpField q.r) 0 θ (fun k => k.rep) fun k => S k.rep := by
  have hr := N21_2.seed_r_pos hq
  have hrep : Measurable (ModField.rep : WPField q.r → PlaneField) := N21_2.measurable_rep hr
  have hpl : plaw q = (wpField q.r).map ModField.rep := N28_3.plane_background_law hq
  obtain ⟨h1, -, h3⟩ := h
  refine ⟨h1, (hSm.comp hrep).aemeasurable, ?_⟩
  simp only [show (Background.plane q.r).U = ⊤ from rfl, ite_true] at h3 ⊢
  obtain ⟨e, he, hs⟩ := h3
  rw [hpl] at he hs
  refine ⟨fun k => e k.rep, ⟨he.1.comp_measurable hrep, ?_⟩, ae_of_ae_map hrep.aemeasurable hs⟩
  rw [← he.2, AEMeasurable.map_map_of_aemeasurable he.1 hrep.aemeasurable]
  rfl

/-- **The two lines of the sample are a conical family**; the rays are the aligned lifts. -/
theorem exists_family (hp : p.good) : ∃ γ : Smp p → Fin 2 → Ray, Measurable γ ∧ (srv p).samples (wpField (ps p).r) (fun k => k.rep) γ ∧
    ∀ᵐ k ∂wpField (ps p).r, ∀ i j : ℤ, Lifts p k i j → γ k 0 = ((one p k).addIndex i).sequence ∧ γ k 1 = ((two p k).addIndex j).sequence := by
  have hg := ps_good hp
  have hk : (ps p).q < 4 := hp.1.2
  have hr := N21_2.seed_r_pos hg
  have hσ := s_pos hp
  have hrep : Measurable (ModField.rep : Smp p → PlaneField) := N21_2.measurable_rep hr
  have hΦ := N40_2Rep.planeVersion_spec hg hk
  obtain ⟨S₀, m0, s0, l0⟩ := exists_sample hg hΦ 0 0
  obtain ⟨S₁, m1, s1, l1⟩ := exists_sample hg hΦ 0 (p.d / (ps p).σ)
  have hγ : Measurable fun h : PlaneField => (![S₀ h, S₁ h] : Fin 2 → Ray) := measurable_pi_iff.2 fun i => by
    fin_cases i
    · exact m0
    · exact m1
  have i0 := N79_1For.prob hp
  refine ⟨fun k => ![S₀ k.rep, S₁ k.rep], hγ.comp hrep, ⟨hg, hk, Or.inr (conical p hp), fits_conic hg, i0,
    ⟨hrep.aemeasurable, (N28_3.plane_background_law hg).symm⟩, fun i => ?_, indep_graph hrep hγ⟩, ?_⟩
  · fin_cases i
    · exact sample_pull hg m0 s0
    · exact sample_pull hg m1 s1
  filter_upwards [N40_3Fin.of_plaw hg l0, N40_3Fin.of_plaw hg l1] with k h0 h1 i j ⟨hi, hj⟩
  have hm : ∀ c, moveField (⊤ : Window) 0 c k.rep = shift k.rep c := fun c => by
    rw [N29_12Fin.move_zero le_rfl, N28_2Fin.restrict_self]
  constructor
  · have e0 : planeVersion (ps p) (nf (ps p).r 0 (0 * (ps p).σ) k.rep) = one p k := by
      unfold one
      rw [N37_1Fin.nf_zero, zero_mul, N21_2.shift_zero, N21_2.reduce_rep hr]
    have h2 := h0 i
    rw [e0, hm, zero_mul, N21_2.shift_zero] at h2
    exact h2 hi
  · have e1 : planeVersion (ps p) (nf (ps p).r 0 (p.d / (ps p).σ * (ps p).σ) k.rep) = two p k := by
      unfold two
      rw [N37_1Fin.nf_zero, div_mul_cancel₀ _ hσ.ne']; rfl
    have h2 := h1 j
    rw [e1, hm, div_mul_cancel₀ _ hσ.ne'] at h2
    exact h2 hj

/-- What is used of one line. -/
structure Ln (q : Seed) (e : PlaneRay) : Prop where
  fine : Fine e
  X : Continuous e.X
  norm : e.U 0 = fracTurn (e.U 0)
  banks : ∀ t : ℚ, e.hasBanks q t
  fresh : ∀ t : ℚ, e.freshTip t

theorem Ln.tip {q : Seed} {e : PlaneRay} (h : Ln q e) : N29_1.TipProps e := h.fine.log.toTipProps
theorem Ln.gen {q : Seed} {e : PlaneRay} (h : Ln q e) : e.generated := h.fine.gen
theorem Ln.contU {q : Seed} {e : PlaneRay} (h : Ln q e) : Continuous e.U := N28_1Fin.continuous_U h.fine.gen
theorem Ln.good {q : Seed} {e : PlaneRay} (h : Ln q e) : e ∈ N22_1Fin.Good := ⟨h.contU, h.tip.cont, h.X⟩

theorem ae_banks {q : Seed} (hq : q.good) (t : ℝ) : ∀ᵐ x ∂entrance q, x.1.hasBanks q t := by
  have i0 := N24_5.isProb_entrance hq
  have hJ := (N24_5.Closed.isEntrance hq).2.1
  obtain ⟨M, n, hS⟩ := N22_1Fin.exists_stopData hJ (τ := fun _ => t) (N25_1Fin.stop_const (ν := entrance q) t)
  exact hS.rep.mono fun x h => h.1

theorem ae_line {q : Seed} (hq : q.good) : ∀ᵐ x ∂entrance q, Continuous x.1.X ∧ x.1.U 0 = fracTurn (x.1.U 0) ∧ (∀ t : ℚ, x.1.hasBanks q t) ∧ ∀ t : ℚ, x.1.freshTip t := by
  have h1 : ∀ᵐ e ∂q.rayLaw, (Continuous e.X ∧ e.U 0 = fracTurn (e.U 0)) ∧ ∀ t : ℚ, e.freshTip t :=
    ((N24_5.planeLaw_rayLaw hq).2.1.mono fun e he => he.2).and (ae_all_iff.2 fun t : ℚ => N38_6Fin.freshStep q.q q.ρ q.μ hq.1 hq.2 t)
  rw [← N24_5.Closed.map_fst_entrance hq] at h1
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, ae_all_iff.2 fun t : ℚ => ae_banks hq (t : ℝ)] with x a b
  exact ⟨a.1.1, a.1.2, b, a.2⟩

theorem ae_ln (hp : p.good) : ∀ᵐ k ∂wpField (ps p).r, Ln (ps p) (one p k) ∧ Ln (ps p) (two p k) := by
  obtain ⟨n, -, hn⟩ := N79_1Fogeo.ae_mid hp
  filter_upwards [hn, N79_1For.ae_one hp (ae_line (ps_good hp)), N79_1For.ae_two hp (ae_line (ps_good hp))] with k a b c
  exact ⟨⟨a.1, b.1, b.2.1, b.2.2.1, b.2.2.2⟩, ⟨a.2.1, c.1, c.2.1, c.2.2.1, c.2.2.2⟩⟩

/-- **The rays of the sample.** -/
structure Rays (p : PairParameters) (γ : Smp p → Fin 2 → Ray) : Prop where
  meas : Measurable γ
  smp : (srv p).samples (wpField (ps p).r) (fun k => k.rep) γ
  lift : ∀ᵐ k ∂wpField (ps p).r, ∀ i j : ℤ, Lifts p k i j → γ k 0 = ((one p k).addIndex i).sequence ∧ γ k 1 = ((two p k).addIndex j).sequence

/-- What is used of almost every sample, with its two lifts. -/
structure Pt (p : PairParameters) (γ : Smp p → Fin 2 → Ray) (k : Smp p) (i j : ℤ) : Prop where
  l1 : Ln (ps p) (one p k)
  l2 : Ln (ps p) (two p k)
  g1 : γ k 0 = ((one p k).addIndex i).sequence
  g2 : γ k 1 = ((two p k).addIndex j).sequence
  rg : ∀ m, Rg (ps p) ⊤ (γ k m)

theorem around_top (m : Fin 2) : around (srv p).b.U ((srv p).z m) = ⊤ := ite_eq_left rfl

theorem ae_pt (hp : p.good) {γ : Smp p → Fin 2 → Ray} (hγ : Rays p γ) :
    ∀ᵐ k ∂wpField (ps p).r, (∃ i j, Lifts p k i j) ∧ ∀ i j, Lifts p k i j → Pt p γ k i j := by
  have hf := hγ.smp.2.2.2
  have hrg : ∀ᵐ k ∂wpField (ps p).r, ∀ m, Rg (ps p) (around (srv p).b.U ((srv p).z m)) (γ k m) := ae_all_iff.2 fun m =>
    N27_5FinHR.ae_rg1 hγ.smp.1 hf.1 (hf.2.2.2.1 m)
  filter_upwards [ae_lifts hp, ae_ln hp, hγ.lift, hrg] with k a b c d
  exact ⟨a, fun i j h => ⟨b.1, b.2, (c i j h).1, (c i j h).2, fun m => around_top (p := p) m ▸ d m⟩⟩

end IGBlueprint.Lib.N79_1Fsp
