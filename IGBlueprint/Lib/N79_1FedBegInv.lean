import IGBlueprint.Lib.N79_1FedCht
import IGBlueprint.Lib.N79_1PosStaEdg
import IGBlueprint.Lib.N78_MemberCut
import IGBlueprint.Lib.N4_1CorrA

/-!
# `BeginStep` of node 79.1: the inverse of the chart

`Φ` in the half disc of radius `2ε`: it is the inverse of `Υ`, holomorphic, keeps the half-plane and the real line, and its argument `a` is
bounded on smaller half discs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N79_1FedBeg

open IGBlueprint
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Fed (Cht Back)
open IGBlueprint.Lib.N79_1PosSta (halfDisc_eq mem_half)

variable {Υ Φ : ℂ → ℂ} {a : ℂ → ℝ} {δ c ε r : ℝ}

theorem mem_disc {ζ : ℂ} : ζ ∈ points (halfDisc c r) ↔ 0 < ζ.im ∧ ‖ζ + c‖ < r := by
  rw [halfDisc_eq, mem_half, and_comm, Complex.ofReal_neg, sub_neg_eq_add]

/-- The full disc. -/
def Dsc (c r : ℝ) : Set ℂ := {ζ : ℂ | ‖ζ + c‖ < r}

theorem isOpen_dsc : IsOpen (Dsc c r) := isOpen_lt (by fun_prop) continuous_const

theorem disc_mono {r r' : ℝ} (h : r ≤ r') : points (halfDisc c r) ⊆ points (halfDisc c r') := fun _ hζ =>
  mem_disc.2 ⟨(mem_disc.1 hζ).1, (mem_disc.1 hζ).2.trans_le h⟩

theorem disc_dsc : points (halfDisc c r) ⊆ Dsc c r := fun _ hζ => (mem_disc.1 hζ).2

theorem ups_conj (h : Cht Υ 0 δ) {z : ℂ} (hz : z ∈ ball (((0 : ℝ) : ℂ)) δ) : Υ (conj z) = conj (Υ z) := by
  have hball : ∀ w ∈ ball (((0 : ℝ) : ℂ)) δ, conj w ∈ ball (((0 : ℝ) : ℂ)) δ := fun w hw => by
    rw [Complex.ofReal_zero, mem_ball_zero_iff] at hw ⊢
    rwa [Complex.norm_conj]
  have hd : DifferentiableOn ℂ (conj ∘ Υ ∘ conj) (ball (((0 : ℝ) : ℂ)) δ) := fun w hw => by
    have h1 : DifferentiableAt ℂ Υ (conj w) := (h.diff _ (hball w hw)).differentiableAt (isOpen_ball.mem_nhds (hball w hw))
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2.differentiableWithinAt
  have hreal : ∀ x : ℝ, |x| < δ → Υ x = (conj ∘ Υ ∘ conj) (x : ℂ) := fun x hx => by
    show Υ x = conj (Υ (conj (x : ℂ)))
    rw [Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_im.2 (h.real x (by rwa [sub_zero]))).symm
  have hfreq : ∃ᶠ w in 𝓝[≠] (((0 : ℝ) : ℂ)), Υ w = (conj ∘ Υ ∘ conj) w := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] (((0 : ℝ) : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact fun e => (ne_of_gt hx) (Complex.ofReal_injective e)⟩
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT h.pos] with x hx
    exact hreal x (by rw [abs_of_pos hx.1]; exact hx.2)
  have he := (h.diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self h.pos) hfreq
  have h3 : Υ z = conj (Υ (conj z)) := he hz
  rw [h3, Complex.conj_conj]

theorem ups_low (h : Cht Υ 0 δ) {z : ℂ} (hz : z ∈ ball (((0 : ℝ) : ℂ)) δ) (h0 : z.im < 0) : (Υ z).im < 0 := by
  have hz' : conj z ∈ ball (((0 : ℝ) : ℂ)) δ := by
    rw [Complex.ofReal_zero, mem_ball_zero_iff] at hz ⊢
    rwa [Complex.norm_conj]
  have h1 := h.up _ hz' (by rw [Complex.conj_im]; linarith)
  rw [ups_conj h hz, Complex.conj_im] at h1
  linarith

theorem ups_zero (h : Cht Υ 0 δ) {z : ℂ} (hz : z ∈ ball (((0 : ℝ) : ℂ)) δ) (h0 : z.im = 0) : (Υ z).im = 0 := by
  have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0)
  rw [e] at hz ⊢
  refine h.real _ ?_
  rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz

section
variable (h : Cht Υ 0 δ) (hB : Back Υ Φ a 0 δ c ε)
include h hB

theorem phi_spec {ζ : ℂ} (hζ : ζ ∈ Dsc c (2*ε)) : Φ ζ ∈ ball (((0 : ℝ) : ℂ)) δ ∧ Υ (Φ ζ) = ζ ∧ (0 < ζ.im → 0 < (Φ ζ).im) ∧
    (ζ.im = 0 → (Φ ζ).im = 0) := by
  obtain ⟨z, hz, rfl⟩ := hB.cov ζ hζ
  rw [hB.left z hz]
  refine ⟨hz, rfl, fun h1 => ?_, fun h1 => ?_⟩
  · rcases lt_trichotomy z.im 0 with h2 | h2 | h2
    · exact absurd (ups_low h hz h2) h1.le.not_gt
    · exact absurd (ups_zero h hz h2) h1.ne'
    · exact h2
  · rcases lt_trichotomy z.im 0 with h2 | h2 | h2
    · exact absurd h1 (ups_low h hz h2).ne
    · exact h2
    · exact absurd h1 (h.up z hz h2).ne'

theorem phi_diff : DifferentiableOn ℂ Φ (Dsc c (2*ε)) := by
  have hn : (ball (((0 : ℝ) : ℂ)) δ).Nontrivial := by
    refine ⟨((0 : ℝ) : ℂ), mem_ball_self h.pos, ((δ / 2 : ℝ) : ℂ), ?_, fun e => ?_⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, sub_zero, Real.norm_of_nonneg (by linarith [h.pos])]
      linarith [h.pos]
    · have := Complex.ofReal_injective e
      linarith [h.pos]
  have h1 := (N78_Member.inv_diff isOpen_ball (convex_ball _ _).isPreconnected hn h.diff h.inj).2
  refine (h1.mono fun ζ hζ => hB.cov ζ hζ).congr fun ζ hζ => ?_
  obtain ⟨z, hz, rfl⟩ := hB.cov ζ hζ
  rw [hB.left z hz, h.inj.leftInvOn_invFunOn hz]

theorem phi_inj : InjOn Φ (Dsc c (2*ε)) := fun ζ hζ ζ' hζ' e => by
  rw [← (phi_spec h hB hζ).2.1, e, (phi_spec h hB hζ').2.1]

/-- Near a real point of the disc. -/
theorem phi_real {t : ℝ} (ht : |t + c| < 2*ε) :
    ∃ x : ℝ, |x| < δ ∧ Φ t = x ∧ Υ x = t ∧ Tendsto Φ (𝓝[H] (t : ℂ)) (𝓝[H] (x : ℂ)) := by
  have hm : (t : ℂ) ∈ Dsc c (2*ε) := by
    show ‖(t : ℂ) + c‖ < 2*ε
    rwa [← Complex.ofReal_add, Complex.norm_real]
  obtain ⟨h1, h2, -, h3⟩ := phi_spec h hB hm
  have e : Φ t = (((Φ t).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h3 (Complex.ofReal_im t))
  refine ⟨(Φ t).re, ?_, e, by rw [← e]; exact h2, ?_⟩
  · rw [e, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, sub_zero] at h1
    exact h1
  · rw [← e]
    refine tendsto_nhdsWithin_iff.2 ⟨((phi_diff h hB).continuousOn.continuousAt (isOpen_dsc.mem_nhds hm)).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_dsc.mem_nhds hm), self_mem_nhdsWithin] with ζ k1 k2
    exact (phi_spec h hB k1).2.2.1 k2

omit h in
/-- **The argument is bounded on a smaller half disc.** -/
theorem arg_bdd (hr : r < 2*ε) : ∃ B, ∀ ζ ∈ points (halfDisc c r), |a ζ| ≤ B := by
  set S : Set ℂ := {ζ : ℂ | 0 < ζ.im} with hS
  have hK : IsCompact (closedBall (-(c : ℂ)) r ∩ {ζ : ℂ | 0 ≤ ζ.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have key : ∃ B, ∀ ζ ∈ (closedBall (-(c : ℂ)) r ∩ {ζ : ℂ | 0 ≤ ζ.im}) ∩ S, |a ζ| ≤ B := by
    refine hK.induction_on (p := fun T => ∃ B, ∀ ζ ∈ T ∩ S, |a ζ| ≤ B) ⟨0, fun ζ hζ => absurd hζ.1 (notMem_empty _)⟩
      (fun T T' hT ⟨B, hb⟩ => ⟨B, fun ζ hζ => hb ζ ⟨hT hζ.1, hζ.2⟩⟩)
      (fun T T' ⟨B, hb⟩ ⟨B', hb'⟩ => ⟨max B B', fun ζ hζ => hζ.1.elim (fun k => (hb ζ ⟨k, hζ.2⟩).trans (le_max_left _ _))
        fun k => (hb' ζ ⟨k, hζ.2⟩).trans (le_max_right _ _)⟩) ?_
    rintro ζ ⟨h1, h2⟩
    have h3 : ‖ζ + c‖ < 2*ε := by
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at h1
      exact h1.trans_lt hr
    have h4 : 𝓝[S] ζ = 𝓝[points (halfDisc c (2*ε))] ζ := by
      have e : points (halfDisc c (2*ε)) = Dsc c (2*ε) ∩ S := by ext w; rw [mem_disc, and_comm]; rfl
      rw [e]
      exact (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_dsc.mem_nhds h3))).symm
    have h5 : ∃ l, Tendsto a (𝓝[S] ζ) (𝓝 l) := by
      rw [h4]
      rcases (show 0 ≤ ζ.im from h2).eq_or_lt with h6 | h6
      · have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h6])
        refine ⟨0, ?_⟩
        rw [e]
        refine hB.zero _ ?_
        rwa [e, ← Complex.ofReal_add, Complex.norm_real] at h3
      · exact ⟨a ζ, hB.lift.1 ζ (mem_disc.2 ⟨h6, h3⟩)⟩
    obtain ⟨l, hl⟩ := h5
    have h6 : ∀ᶠ w in 𝓝[S] ζ, |a w| ≤ |l| + 1 := (hl.abs.eventually_lt_const (lt_add_one _)).mono fun _ => le_of_lt
    obtain ⟨O, hO, h7⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h6
    exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, |l| + 1, fun w hw => h7 hw⟩
  obtain ⟨B, hb⟩ := key
  refine ⟨B, fun ζ hζ => hb ζ ⟨⟨?_, (mem_disc.1 hζ).1.le⟩, (mem_disc.1 hζ).1⟩⟩
  rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  exact (mem_disc.1 hζ).2.le

end

end IGBlueprint.Lib.N79_1FedBeg
