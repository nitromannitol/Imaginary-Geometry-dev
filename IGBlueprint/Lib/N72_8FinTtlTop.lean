import IGBlueprint.Lib.N65_1FinSam
import IGBlueprint.Lib.N4_5ZP
import InteractingSLE.Spec.RealContact.TermSide
import QuantumZipper.Proofs.Complex.TopoEilenberg
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Node 72.8, `TurnPlane`: topology

`disk_compl`: the one to one continuous image of a closed half disc does not separate the plane. `no_right`: a region off the past of a stage which the stage reaches later does not
have a real point `y' ∈ (0, y)` on its boundary, if the past visits `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg)
open QuantumZipper (fwdHull)

/-- The closed half disc. -/
def hdk (R : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ ≤ R}

theorem hdk_eq (R : ℝ) : hdk R = {z : ℂ | 0 ≤ z.im} ∩ closedBall 0 R := by
  ext z; simp [hdk]

theorem hdk_compact (R : ℝ) : IsCompact (hdk R) := by
  rw [hdk_eq]
  exact (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const Complex.continuous_im)

theorem hdk_convex (R : ℝ) : Convex ℝ (hdk R) := by
  rw [hdk_eq]
  exact (convex_halfSpace_im_ge 0).inter (convex_closedBall 0 R)

/-- A retraction of the plane onto the closed half disc. -/
def ret (R : ℝ) (z : ℂ) : ℂ := (((max 1 (‖(⟨z.re, max z.im 0⟩ : ℂ)‖ / R))⁻¹ : ℝ) : ℂ) * ⟨z.re, max z.im 0⟩

theorem ret_cont (R : ℝ) : Continuous (ret R) := by
  have h1 : Continuous fun z : ℂ => (⟨z.re, max z.im 0⟩ : ℂ) := by
    have : (fun z : ℂ => (⟨z.re, max z.im 0⟩ : ℂ)) = fun z => (z.re : ℂ) + ((max z.im 0 : ℝ) : ℂ) * Complex.I := by
      funext z; exact (Complex.mk_eq_add_mul_I _ _)
    rw [this]; fun_prop
  refine (Complex.continuous_ofReal.comp (Continuous.inv₀ (continuous_const.max (h1.norm.div_const R)) fun z => ?_)).mul h1
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem ret_mem {R : ℝ} (hR : 0 < R) (z : ℂ) : ret R z ∈ hdk R := by
  set u : ℂ := ⟨z.re, max z.im 0⟩ with hu
  set m := max 1 (‖u‖ / R) with hm
  have h0 : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : ‖u‖ / R ≤ m := le_max_right _ _
  constructor
  · show 0 ≤ (((m⁻¹ : ℝ) : ℂ) * u).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (inv_pos.2 h0).le (le_max_right _ _)
  · show ‖((m⁻¹ : ℝ) : ℂ) * u‖ ≤ R
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h0).le, inv_mul_le_iff₀ h0]
    rwa [div_le_iff₀ hR] at h1

theorem ret_id {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ hdk R) : ret R z = z := by
  have h1 : (⟨z.re, max z.im 0⟩ : ℂ) = z := by rw [max_eq_left hz.1]
  unfold ret
  rw [h1, max_eq_left ((div_le_one hR).2 hz.2)]
  simp

/-- **A continuous function without zeros on the closed half disc has a logarithm.** -/
theorem hdk_log {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ} (hF : ContinuousOn F (hdk R)) (h0 : ∀ z ∈ hdk R, F z ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z ∈ hdk R, Complex.exp (L z) = F z := by
  let f : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨F (ret R z), h0 _ (ret_mem hR z)⟩,
    (hF.comp_continuous (ret_cont R) (ret_mem hR)).subtype_mk _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 (Complex.log (F (ret R 0)))
    (Subtype.ext (Complex.exp_log (h0 _ (ret_mem hR 0))))
  refine ⟨L, L.continuous, fun z hz => ?_⟩
  have h := congrArg Subtype.val (congrFun hL z)
  change Complex.exp (L z) = F (ret R z) at h
  rw [h, ret_id hR hz]

/-- **The image of the closed half disc does not separate the plane.** -/
theorem disk_compl {R : ℝ} (hR : 0 < R) {Γ : ℂ → ℂ} (hc : ContinuousOn Γ (hdk R)) (hi : InjOn Γ (hdk R)) : IsConnected (Γ '' hdk R)ᶜ := by
  have hS : IsCompact (Γ '' hdk R) := (hdk_compact R).image_of_continuousOn hc
  obtain ⟨a, ha⟩ : ((Γ '' hdk R)ᶜ).Nonempty := by
    obtain ⟨M, hM⟩ := hS.isBounded.subset_closedBall 0
    refine ⟨((|M| + 1 : ℝ) : ℂ), fun h => ?_⟩
    have := mem_closedBall_zero_iff.1 (hM h)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith [le_abs_self M]
  -- the inverse is continuous
  let g : ℂ → ℂ := Function.invFunOn Γ (hdk R)
  have hg : ∀ z ∈ hdk R, g (Γ z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hgc : ContinuousOn g (Γ '' hdk R) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨Γ '' (hdk R ∩ C), ((hdk_compact R).inter_right hC).image_of_continuousOn (hc.mono inter_subset_left) |>.isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨h1, z, hz, rfl⟩
      exact ⟨⟨z, ⟨hz, by rw [mem_preimage, hg z hz] at h1; exact h1⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, h1⟩, rfl⟩, h2⟩
      exact ⟨by rw [mem_preimage, hg z hz]; exact h1, h2⟩
  refine ⟨⟨a, ha⟩, ?_⟩
  have key : ∀ b ∈ (Γ '' hdk R)ᶜ, b ∈ connectedComponentIn (Γ '' hdk R)ᶜ a := fun b hb => by
    refine QuantumZipper.CA.Topo.not_separates_of_hasLogOn hS ha hb ?_
    have ne : ∀ {c : ℂ}, c ∉ Γ '' hdk R → ∀ z ∈ hdk R, Γ z - c ≠ 0 := fun hc z hz h => hc ⟨z, hz, sub_eq_zero.1 h⟩
    obtain ⟨L, h1, h2⟩ := hdk_log hR (F := fun z => (Γ z - a) / (Γ z - b))
      ((hc.sub continuousOn_const).div (hc.sub continuousOn_const) (ne hb)) fun z hz => div_ne_zero (ne ha z hz) (ne hb z hz)
    refine ⟨L ∘ g, h1.comp_continuousOn hgc, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    show Complex.exp (L (g (Γ z))) = _
    rw [hg z hz]; exact h2 z hz
  have e : connectedComponentIn (Γ '' hdk R)ᶜ a = (Γ '' hdk R)ᶜ := subset_antisymm (connectedComponentIn_subset _ _) key
  rw [← e]; exact isPreconnected_connectedComponentIn

variable {w : Word} {X : Stage}

/-- **No later region behind a contact.** `U` lies in the half-plane off the past up to `t₁`, the stage is in the closure of `U` at a later time, and the past visits `0` and `y`. Then
`U` does not contain a half disc at a real point between `0` and `y` off the past. -/
theorem no_right (hX : Reg w X) {t₁ s : ℝ≥0} (h1 : t₁ < s) (hs : (s : ℝ≥0∞) < X.life) {y y' : ℝ} (he : X.η t₁ = (y : ℂ)) (h0 : 0 < y') (hy : y' < y)
    (hy' : (y' : ℂ) ∉ X.η '' Icc 0 t₁) {U : Set ℂ} (hU : IsPreconnected U) (hUH : U ⊆ QuantumZipper.H) (hd : ∀ z ∈ U, z ∉ X.η '' Icc 0 t₁)
    (hsH : X.η s ∈ QuantumZipper.H) (hsU : X.η s ∈ closure U) {ρ : ℝ} (hρ : 0 < ρ) (hb : QuantumZipper.H ∩ ball (y' : ℂ) ρ ⊆ U) : False := by
  have ht : (t₁ : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 h1).trans hs
  have hK : IsCompact (X.η '' Icc 0 t₁) := isCompact_Icc.image hX.cont
  have e := N65_1Fin.hull_eq hX ht
  -- a ball at the later point
  have hsK : X.η s ∉ X.η '' Icc 0 t₁ := by
    rintro ⟨r, hr, h⟩
    have := hX.inj (show ((r : ℝ≥0) : ℝ≥0∞) ≤ X.life from (ENNReal.coe_le_coe.2 hr.2).trans ht.le) (show ((s : ℝ≥0) : ℝ≥0∞) ≤ X.life from hs.le) h
    exact absurd (this ▸ hr.2) (not_le.2 h1)
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (QuantumZipper.isOpen_H.inter hK.isClosed.isOpen_compl) _ ⟨hsH, hsK⟩
  have hcl : X.η s ∈ closure (QuantumZipper.H \ fwdHull X.toDrive.realDriver t₁) := by
    refine closure_mono (sdiff_subset_sdiff_right ?_) (N4_5ZP.eta_mem_closure hX.gen hX.fr.1 hX.zero hs)
    exact N4_5ZP.fwdHull_mono (NNReal.coe_le_coe.2 h1.le)
  obtain ⟨z₁, hz₁, hz₁'⟩ := Metric.mem_closure_iff.1 hcl δ hδ
  obtain ⟨z₂, hz₂, hz₂'⟩ := Metric.mem_closure_iff.1 hsU δ hδ
  have hP : IsPreconnected (ball (X.η s) δ ∪ U) := IsPreconnected.union z₂ (by rw [mem_ball']; exact hz₂') hz₂ (convex_ball _ _).isPreconnected hU
  have hoff := N62_8Fin.off_hull hK e hP (union_subset (fun z hz => (hδs hz).1) hUH) (by
    rintro z (hz | hz)
    exacts [(hδs hz).2, hd z hz]) (Or.inl (by rw [mem_ball']; exact hz₁')) hz₁.2
  -- the point `y'` is enclosed
  have h2 := InteractingSLE.RealContact.Term.mem_closure_fillH_between (γ := X.η) (a := t₁) hX.cont.continuousOn
    (fun t h => hX.gen.2.1 t ((ENNReal.coe_le_coe.2 h).trans ht.le)) (u₁ := 0) (u₂ := t₁) zero_le le_rfl (by rw [hX.gen.1.1]; rfl) (by rw [he]; exact Complex.ofReal_im _)
    (r := y') (by rw [hX.gen.1.1]; simpa using h0) (by rw [he, Complex.ofReal_re]; exact hy) hy'
  rw [← e] at h2
  obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.1 h2 ρ hρ
  have hzH : z ∈ QuantumZipper.H := by rw [e] at hz; exact hz.1
  exact (hoff (Or.inr (hb ⟨hzH, by rw [mem_ball']; exact hz'⟩))).2 hz

end IGBlueprint.Lib.N72_8Fin.Ttl
