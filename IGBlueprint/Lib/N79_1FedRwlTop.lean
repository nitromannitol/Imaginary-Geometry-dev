import IGBlueprint.Lib.N79_1FedRwlFlt
import IGBlueprint.Lib.N79_1FedRwlTra
import IGBlueprint.Lib.N79_1FedConTop
import IGBlueprint.Lib.N37_4FinBnkFaiA

/-!
# `LinePart` of node 79.1

`linePart : LinePart`, the exact text of `N79_1FedRwfPts`. The word is replaced by one without passive marks (`clean`). `ContactStep` is used for countably many
small half discs with the inverse of `Φ` as chart (`fits`), the lines of the small half discs are arcs of the lines of the given one (`Lines`), and the traces are
compared near the contact (`traces`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedRwl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedRwf (Inner LinePart)
open IGBlueprint.Lib.N79_1FedPsd (flat flatLine Reader)
open IGBlueprint.Lib.N79_1FedCon (mem_disc stepsOf stepsOf_valid steps_word)
open IGBlueprint.AnnularCut (halfDisc)

variable {Φ : ℂ → ℂ} {a : ℂ → ℝ} {c ε q v : ℝ}

/-- The field of the small half disc is the restriction of the field of the large one. -/
theorem restrict_coord (I : Inner Φ a c ε) {c₁ ε₁ : ℝ} (h : |c₁ - c| + ε₁ ≤ ε) (g : HField) :
    restrictField (halfDisc c₁ ε₁) (coordField (halfDisc c ε) Φ a (chi q) g) = coordField (halfDisc c₁ ε₁) Φ a (chi q) g := by
  have hε := I.pos
  have h2 : ∀ ζ ∈ points (halfDisc c ε), 0 < ζ.im ∧ ‖ζ + c‖ < 2 * ε := fun ζ hζ =>
    ⟨(mem_disc.1 hζ).1, by have := (mem_disc.1 hζ).2; linarith⟩
  exact N27_5FinHR.restrict_pull (U := hWin) (small_win h) (I.diff.mono fun ζ hζ => (h2 ζ hζ).2) (I.inj.mono fun ζ hζ => (h2 ζ hζ).2)
    (fun ζ hζ => I.up ζ (h2 ζ hζ).2 (h2 ζ hζ).1) (continuousOn_const.mul (I.lift.1.mono fun ζ hζ => mem_disc.2 (h2 ζ hζ))) g

/-- The data of the clean word at the points of the flat side. -/
theorem data_clean (I : Inner Φ a c ε) {w w' : Word}
    (hcl : ∀ x v ρ : ℝ, 0 < ρ → x ≠ 0 → (∀ t : ℝ, |t - x| < ρ → t ∉ w.marks → w.heights q t = v) → x ∉ w'.marks ∧ w'.heights q x = v)
    (hd : ∀ x : ℝ, |x + c| < 2 * ε → (Φ x).re ≠ 0 ∧ ((Φ x).re ∉ w.marks → w.heights q (Φ x).re = v)) {x : ℝ} (hx : |x + c| < 2 * ε) :
    (Φ x).re ≠ 0 ∧ (Φ x).re ∉ w'.marks ∧ w'.heights q (Φ x).re = v := by
  obtain ⟨ρ, hρ, hs⟩ := sees I (real_big hx)
  refine ⟨(hd x hx).1, hcl _ v ρ hρ (hd x hx).1 fun t ht hn => ?_⟩
  obtain ⟨ζ, hζ, e⟩ := hs (show (t : ℂ) ∈ ball (Φ x) ρ by rwa [pt_real I hx, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real])
  have h1 := of_big hζ
  have h2 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [real_of I h1 (by rw [e]; exact Complex.ofReal_im t)])
  rw [h2] at h1 e
  have h3 := (hd ζ.re (by rwa [← Complex.ofReal_add, Complex.norm_real] at h1)).2
  rw [e, Complex.ofReal_re] at h3
  exact h3 hn

/-- `ContactStep` in one small half disc. -/
def Touch (q v : ℝ) (Φ : ℂ → ℂ) (a : ℂ → ℝ) (c ε : ℝ) (c₁ ε₁ : ℚ) (x₀ δ : ℝ) (k : Curve × HField) : Prop :=
  ∀ τ ∈ Ioo (0:ℝ) 1, ∀ x₁ : ℝ, k.1.run τ = pt x₁ → |x₁ - x₀| < δ → ‖back Φ c ε x₁ + ((c₁ : ℝ) : ℂ)‖ < ε₁ →
    ∃ y : ℚ, |(y : ℝ) - c₁| < ε₁ ∧ ((flat v).word q (-(y : ℝ)) 0).ready ∧ ∃ u v' : ℝ, 0 ≤ u ∧ u < τ ∧ τ < v' ∧ v' ≤ 1 ∧
      N79_1Fed.Runs (back Φ c ε) x₀ δ k.1 (flatLine q v c₁ ε₁ y (coordField (halfDisc c₁ ε₁) Φ a (chi q) k.2)) u v'

theorem touch (hq : flowing q) (I : Inner Φ a c ε) {w : Word} (hw : w.legal)
    (hd : ∀ x : ℝ, |x + c| < 2 * ε → (Φ x).re ≠ 0 ∧ (Φ x).re ∉ w.marks ∧ w.heights q (Φ x).re = v) {c₁ ε₁ : ℚ} {x₀ δ : ℝ}
    (hF : Fit Φ a c ε c₁ ε₁ x₀ δ) : ∀ᵐ k ∂paired q w, Touch q v Φ a c ε c₁ ε₁ x₀ δ k := by
  refine N79_1FedCon.contactStep q hq w hw (flat v) (flat_valid v) v (fun _ _ => rfl) (back Φ c ε) Φ a x₀ δ c₁ ε₁ hF.cht hF.bck (fun x hx => ?_)
    (fun y => flatLine q v c₁ ε₁ y) fun y hy hr => flat_spec hq v hy hr
  have hz : (x : ℂ) ∈ ball (x₀ : ℂ) δ := by rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  obtain ⟨g1, g2⟩ := hF.pre hz
  have h2 : back Φ c ε x = ((back Φ c ε x).re : ℂ) := Complex.ext rfl (by simp [real_of I g1 (by rw [g2]; exact Complex.ofReal_im x)])
  rw [h2] at g1 g2
  have h3 := hd _ (by rwa [← Complex.ofReal_add, Complex.norm_real] at g1)
  rwa [g2, Complex.ofReal_re] at h3

/-- **One line in the half-plane, read by an `Inner` chart.** -/
theorem linePart : LinePart := by
  intro q hq V hV w hw v c ε Φ a I hdat
  obtain ⟨w', hw', hpp, hcl⟩ := clean hq hw
  have hd := fun (x : ℝ) (hx : |x + c| < 2 * (ε : ℝ)) => data_clean I hcl hdat hx
  rw [hpp]
  have hmap := (steps_word hq hw').2.1
  have hA := law_transfer (q := q) (stepsOf_valid q w') (flat_valid v) I (fun x hx => ⟨fun h => (hd x hx).2.1 (N42_1Fin.breaks_iff.1 h), (hd x hx).2.2⟩)
    (fun _ _ => rfl) (P := fun G => V c ε G = v ∧ Lines q v c ε G) (((hV c ε (by exact_mod_cast I.pos)).2 v).and (flat_big hq v c ε))
  have hall := ae_of_ae_map measurable_snd.aemeasurable (hmap.symm ▸ hA)
  have hcon : ∀ᵐ k ∂paired q w', ∀ c₁ ε₁ : ℚ, (∃ x₀ δ : ℝ, Fit Φ a c ε c₁ ε₁ x₀ δ) →
      ∃ x₀ δ : ℝ, Fit Φ a c ε c₁ ε₁ x₀ δ ∧ Touch q v Φ a c ε c₁ ε₁ x₀ δ k := by
    refine ae_all_iff.2 fun c₁ => ae_all_iff.2 fun ε₁ => ?_
    by_cases h : ∃ x₀ δ : ℝ, Fit Φ a c ε c₁ ε₁ x₀ δ
    · obtain ⟨x₀, δ, hF⟩ := h
      filter_upwards [touch hq I hw' hd hF] with k hk _ using ⟨x₀, δ, hF, hk⟩
    · exact Eventually.of_forall fun k h' => absurd h' h
  filter_upwards [hall, hcon, N37_4Fin.path_offl hq (N5_2.ready_of_legal hw')] with k ⟨h1, h2, h3⟩ h4 h5
  refine ⟨h1, fun σ hσ x₁ hx hσe => ?_⟩
  obtain ⟨c₁, ε₁, g1, g2⟩ := fits I hx
  obtain ⟨x₀, δ, hF, hT⟩ := h4 c₁ ε₁ g2
  have hx2 : |x₁ + c| < 2 * (ε : ℝ) := by have := I.pos; linarith
  have e1 := pt_real I hx2
  have hm : Φ x₁ ∈ ball (x₀ : ℂ) δ := by
    obtain ⟨z, hz, e⟩ := hF.bck.cov x₁ (real_big (by have := hF.bck.pos; linarith))
    rw [← e, hF.bck.left z hz]; exact hz
  obtain ⟨y, y1, y2, u, v', u1, u2, u3, u4, hR⟩ := hT σ hσ (Φ x₁).re (by rw [hσe, ← e1])
    (by rwa [e1, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hm)
    (by rw [← e1, back_left I (real_big hx2)]; exact real_big g1)
  have y3 := near_mono hF.small y1
  have hN := h2 y y3 y2
  have hs := h3 c₁ ε₁ y y1 hF.small y2
  rw [restrict_coord I hF.small] at hs
  have hNt : (flatLine q v c ε y (coordField (halfDisc c ε) Φ a (chi q) k.2)).trace ⊆ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ ≤ ε} := fun x hx => by
    obtain ⟨ζ, hζ, rfl⟩ := hN.near hx
    obtain ⟨z, e, hz⟩ := N79_1Clo.half_mem (hN.half hx) (OnePoint.coe_ne_infty ζ)
    obtain rfl := OnePoint.coe_injective e
    exact ⟨ζ, ⟨hz, by rwa [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hζ⟩, rfl⟩
  exact ⟨y, y3, y2, hNt, traces I hF h5.1 hN.simple hNt hx hσe u1 u2 u3 u4 ⟨hR.1, N63_1Fin.subarc_trans hR.2 hs⟩⟩

end IGBlueprint.Lib.N79_1FedRwl
