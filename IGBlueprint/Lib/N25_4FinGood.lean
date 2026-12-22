import IGBlueprint.Lib.N25_4FinSel
import IGBlueprint.Lib.N25_4FinDecay
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N25_1FinPlane
import IGBlueprint.Gauges

/-!
# Node 25.4: the normalized bump near the wall

`cg_local`: the residual of a local mean is conditionally Gaussian on every test. `nb y t` is the
normalized radial bump of radius `t/16` about `y`. `good_point`: if `y` is at distance of order `t`
from a connected wall of definite size, and the windows `W ⊆ W₂` have the same part in the disk
window `B`, then one member of the family is selected for both windows and leaves in both a
variance of at most a constant times `θ^K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_4Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N25_1Fin N25_3Fin N22_1Fin N2_3
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos bumpFun_le bumpFun_nonneg
  bumpFun_eq_zero coe_bumpTest)

/-! ### The residual -/

section Residual

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem cg_local (hG : G ≤ mΩ) {A : Ω → Window} {X : Ω → Fld ⊤} (hXm : AEMeasurable X P)
    (hA : ∀ᵐ x ∂P, ZBAdmissible (A x)) (hX : GreenGiven P G X (fun _ => 0) (points ∘ A))
    (ψ : TestC) : CG P G (fun x => X x ψ) fun x => greenCov (points (A x)) ψ ψ := by
  have hm : ∀ χ : TestC, AEMeasurable (fun x => X x χ) P := fun χ =>
    (measurable_distOn_apply χ).comp_aemeasurable hXm
  have hc : ∀ χ : TestC, condExp G P (fun x => cis (X x χ)) =ᵐ[P]
      fun x => egau (greenCov (points (A x)) χ χ) := fun χ =>
    (hX.2.2 χ).trans (ae_of_all _ fun x => charGaussian_zero _)
  refine ⟨hm ψ, ?_, ?_, fun s S hS => ?_⟩
  · have h1 : StronglyMeasurable[G] (condExp G P fun x => cis (X x ψ)) := stronglyMeasurable_condExp
    refine ⟨fun x => -2 * Real.log ‖condExp G P (fun x => cis (X x ψ)) x‖, ?_, ?_⟩
    · exact ((Real.measurable_log.comp h1.norm.measurable).const_mul (-2)).stronglyMeasurable
    · filter_upwards [hc ψ] with x hx
      rw [hx, egau, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]; ring
  · filter_upwards [hA] with x hx
    have := norm_rv_sq hx ψ
    show 0 ≤ greenCov ((A x : Set ℂ)) ψ ψ
    rw [← this]; positivity
  · have e1 : (fun x => cis (s * X x ψ)) = fun x => cis (X x (s • ψ)) := by
      funext x; rw [map_smul, smul_eq_mul]
    rw [e1, ← setIntegral_condExp hG (N25_1Fin.integrable_cis (hm _)) hS]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hc (s • ψ), hA] with x hx hAx
    rw [hx]
    have h2 := norm_rv_sq hAx (s • ψ)
    rw [rv_smul hAx, norm_smul, mul_pow, norm_rv_sq hAx, Real.norm_eq_abs, sq_abs] at h2
    show egau (greenCov ((A x : Set ℂ)) (s • ψ : TestC) (s • ψ : TestC)) = _
    rw [← h2]; rfl

/-- A harmonic distribution does not see Laplacians of tests in its window. -/
theorem harm_kills {T : Fld ⊤} {W : Window} (hT : HarmonicDist T (points W)) {n : ℕ}
    (h : kSet (ix n).1 ⊆ points W) : T (lapT n) = 0 := by
  obtain ⟨g, hg, hr⟩ := hT
  have hs := fam_subset h
  have h1 : tsupport (lapT n : ℂ → ℝ) ⊆ points W :=
    (tsupport_cmTest_subset (fam n).2).trans hs
  rw [hr (lapT n) h1]
  exact HarmLoc.integral_mul_cmTest_of_harmonic W.isOpen hg (zsTest (fam n).2) hs

end Residual

/-! ### The bump -/

/-- the size of the normalized bump -/
def C₀ : ℝ := 256 * expNegInvGlue 1 / bumpMass

theorem C₀_nonneg : 0 ≤ C₀ :=
  div_nonneg (mul_nonneg (by norm_num) (expNegInvGlue.nonneg 1)) bumpMass_pos.le

/-- the normalized bump of radius `t/16` -/
def nb (y : ℂ) {t : ℝ} (ht : 0 < t) : TestC :=
  ((t / 16) ^ 2 * bumpMass)⁻¹ •
    (bumpTest y (by positivity : 0 < t / 16) (subset_univ _) : TestC)

theorem nb_apply (y : ℂ) {t : ℝ} (ht : 0 < t) (x : ℂ) :
    nb y ht x = ((t / 16) ^ 2 * bumpMass)⁻¹ * bumpFun y (t / 16) x := rfl

theorem nb_bound (y : ℂ) {t : ℝ} (ht : 0 < t) (x : ℂ) : |nb y ht x| ≤ C₀ / t ^ 2 := by
  have hb := bumpMass_pos
  rw [nb_apply, abs_of_nonneg (mul_nonneg (by positivity) (bumpFun_nonneg _ _ _))]
  calc ((t / 16) ^ 2 * bumpMass)⁻¹ * bumpFun y (t / 16) x
      ≤ ((t / 16) ^ 2 * bumpMass)⁻¹ * expNegInvGlue 1 :=
        mul_le_mul_of_nonneg_left (bumpFun_le _ _ _) (by positivity)
    _ = C₀ / t ^ 2 := by unfold C₀; field_simp; norm_num

theorem nb_supp (y : ℂ) {t : ℝ} (ht : 0 < t) {x : ℂ} (hx : nb y ht x ≠ 0) : dist x y < t / 16 := by
  by_contra h
  refine hx ?_
  rw [nb_apply, bumpFun_eq_zero (by positivity) (not_lt.1 h), mul_zero]

/-! ### Selection near the wall -/

theorem circle_meets {F : Set ℂ} (hF : IsConnected F) {a : ℂ} (ha : a ∈ F) {ρ : ℝ}
    (hb : ∃ b ∈ F, ρ ≤ ‖b - a‖) {s : ℝ} (hs : s ∈ Ioo 0 ρ) : ∃ z, ‖z - a‖ = s ∧ z ∈ F := by
  obtain ⟨b, hbF, hb⟩ := hb
  have hc : ContinuousOn (fun z : ℂ => ‖z - a‖) F := by fun_prop
  have h1 := hF.isPreconnected.intermediate_value ha hbF hc
  obtain ⟨z, hz, hzs⟩ := h1 ⟨by simpa using hs.1.le, hs.2.le.trans hb⟩
  exact ⟨z, hzs, hz⟩

theorem mem_Rs_congr {φ : TestC} {B V V' : Window} (h : V ⊓ B = V' ⊓ B) (η : ℝ) (n : ℕ) :
    V ∈ Rs φ B η n ↔ V' ∈ Rs φ B η n := by
  unfold Rs
  rw [mem_ofPred_eq, mem_ofPred_eq, h]

theorem mem_disjointed_iff (R : ℕ → Set Window) (n : ℕ) (V : Window) :
    V ∈ disjointed R n ↔ V ∈ R n ∧ ∀ j < n, V ∉ R j := by
  rw [disjointed_eq_inter_compl]
  simp only [mem_inter_iff, mem_iInter, mem_compl_iff]

/-- **One selection for both windows.** -/
theorem good_point : ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (W W₂ B : Window) (y : ℂ) (t ρ : ℝ) (ht : 0 < t) (K : ℕ), ZBAdmissible W₂ → W ≤ W₂ →
      W ⊓ B = W₂ ⊓ B → IsConnected (points W₂)ᶜ →
      t / 2 ≤ infDist y (points W₂)ᶜ → infDist y (points W₂)ᶜ ≤ 3 * t →
      (∀ a, ∃ b ∈ (points W₂)ᶜ, ρ ≤ ‖b - a‖) → 2 ^ K * (4 * t) ≤ ρ →
      ball y (3 * t + 2 ^ K * (4 * t)) ⊆ points B →
      ∃ n, W ∈ disjointed (Rs (nb y ht) B (C * θ ^ K)) n ∧
        W₂ ∈ disjointed (Rs (nb y ht) B (C * θ ^ K)) n ∧
        kSet (ix n).1 ⊆ points W ∧
        greenCov (points W) (rem (nb y ht) n) (rem (nb y ht) n) ≤ 4 * (C * θ ^ K) ∧
        greenCov (points W₂) (rem (nb y ht) n) (rem (nb y ht) n) ≤ 4 * (C * θ ^ K) := by
  obtain ⟨C, θ, hC, hθ, hθ1, hdec⟩ := decay
  refine ⟨C * C₀ ^ 2 + 1, θ, by positivity, hθ, hθ1, ?_⟩
  intro W W₂ B y t ρ ht K hW₂ hWW hB hconn hd1 hd2 hsp hK hball
  have hW : ZBAdmissible W := InteractingSLE.GFF.zbAdmissible_mono hWW hW₂
  set η := (C * C₀ ^ 2 + 1) * θ ^ K with hη
  have hη0 : 0 < η := by positivity
  have hV : ZBAdmissible (W ⊓ B) := InteractingSLE.GFF.zbAdmissible_mono inf_le_left hW
  -- the first index
  classical
  have hex := exists_Rs (nb y ht) B hη0 hV
  set n := Nat.find hex with hn
  have hnW : W ∈ Rs (nb y ht) B η n := Nat.find_spec hex
  have hnl : ∀ j < n, W ∉ Rs (nb y ht) B η j := fun j hj => Nat.find_min hex hj
  have hsub : kSet (ix n).1 ⊆ points (W ⊓ B) := hnW.1
  -- the nearest point of the wall
  have hcl : IsClosed (points W₂)ᶜ := W₂.isOpen.isClosed_compl
  obtain ⟨a, haF, had⟩ := hcl.exists_infDist_eq_dist hconn.nonempty y
  rw [had, dist_eq_norm] at hd1 hd2
  have hcirc : ∀ s ∈ Ioo 0 (2 ^ K * (4 * t)), ∃ z, ‖z - a‖ = s ∧ z ∈ (points W₂)ᶜ := fun s hs =>
    circle_meets hconn haF (hsp a) ⟨hs.1, hs.2.trans_le hK⟩
  have hsupp : ∀ x, nb y ht x ≠ 0 → t / 4 < ‖x - a‖ ∧ ‖x - a‖ < 4 * t := fun x hx => by
    have h1 := nb_supp y ht hx
    rw [dist_eq_norm] at h1
    have h2 := norm_add_le (x - y) (y - a)
    have h3 := norm_sub_le (x - a) (x - y)
    rw [sub_add_sub_cancel] at h2
    rw [sub_sub_sub_cancel_left] at h3
    constructor <;> linarith
  have hin : ∀ z, ‖z - a‖ < 2 ^ K * (4 * t) → z ∈ points B := fun z hz => by
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    have h2 := norm_sub_le (z - a) (y - a)
    rw [sub_sub_sub_cancel_right] at h2
    linarith
  have h1 := hdec W (W ⊓ B) a t C₀ K (nb y ht) hW inf_le_left ht C₀_nonneg (nb_bound y ht) hsupp
    (fun s hs => (hcirc s hs).imp fun z hz => ⟨hz.1, fun h => hz.2 (hWW h)⟩)
    fun z hz hza => ⟨hz, hin z hza⟩
  have h2 := hdec W₂ (W ⊓ B) a t C₀ K (nb y ht) hW₂ (inf_le_left.trans hWW) ht C₀_nonneg
    (nb_bound y ht) hsupp (fun s hs => hcirc s hs) fun z hz hza => by
      rw [hB]; exact ⟨hz, hin z hza⟩
  have hle : C * C₀ ^ 2 * θ ^ K ≤ η := by
    rw [hη]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : ‖rv (W ⊓ B) (nb y ht) - gd (up (fam n))‖ ^ 2 ≤ η := by
    rw [← gc_rem hV _ hsub]; exact hnW.2
  have key : ∀ V : Window, ZBAdmissible V → kSet (ix n).1 ⊆ points V →
      ‖rv V (nb y ht) - rv (W ⊓ B) (nb y ht)‖ ^ 2 ≤ C * C₀ ^ 2 * θ ^ K →
      greenCov (points V) (rem (nb y ht) n) (rem (nb y ht) n) ≤ 4 * η := fun V hV hs hd => by
    rw [gc_rem hV _ hs]
    have h4 := norm_add_le (rv V (nb y ht) - rv (W ⊓ B) (nb y ht))
      (rv (W ⊓ B) (nb y ht) - gd (up (fam n)))
    rw [sub_add_sub_cancel] at h4
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [sq_nonneg (‖rv V (nb y ht) - rv (W ⊓ B) (nb y ht)‖ -
      ‖rv (W ⊓ B) (nb y ht) - gd (up (fam n))‖)]
  have hsW : kSet (ix n).1 ⊆ points W := hsub.trans inter_subset_left
  refine ⟨n, (mem_disjointed_iff _ _ _).2 ⟨hnW, hnl⟩, (mem_disjointed_iff _ _ _).2
    ⟨(mem_Rs_congr hB _ _).1 hnW, fun j hj h => hnl j hj ((mem_Rs_congr hB _ _).2 h)⟩, hsW,
    key W hW hsW h1, key W₂ hW₂ (hsW.trans hWW) h2⟩

end IGBlueprint.Lib.N25_4Fin
