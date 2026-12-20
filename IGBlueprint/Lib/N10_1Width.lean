import IGBlueprint.Lib.N10_1Collisions

/-! Starting the drift estimate when H has fallen to a fixed fraction
of x. This avoids differentiating a random time change. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1

variable {nL nR : ℕ} (K : CapObs nL nR)

def widthScale (B α : ℝ) := 4 + 2 * B / α

def upperFactor (B α b : ℝ) := 1 / 4 + (1 + (B / (2 * α) + b)) ^ α

def ratioQ (z : Pt nL nR) := Real.exp (z.1.2 - Real.log (cH K z))

variable {K} {z : Pt nL nR}

theorem widthScale_ge {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α) : 4 ≤ widthScale B α :=
  le_add_of_nonneg_right (by positivity)

theorem liveY_le (hz : z ∈ liveRegion K) (hW : cW K z ≤ cR K z) : cY K z ≤ 1 := by
  apply (div_le_one hz.2.1).mpr
  exact sub_le_sub_left hW _

theorem liveJ_le (hz : z ∈ liveRegion K) (hW : cW K z ≤ cR K z) (hN : 2 ≤ cN K z)
    (hα : 0 < K.α) (hB : 0 ≤ K.B) (hb : 0 ≤ K.b) :
    liveJ K z ≤ 1 + (K.B / (2 * K.α) + K.b) := by
  refine add_le_add (liveY_le hz hW) (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_left hB (by positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_liftRatio _))
  · exact div_le_self hb (by linarith)

theorem livePhi_early {x : ℝ} (hx : 0 < x) (hz : z ∈ liveRegion K)
    (hW : cW K z ≤ cR K z) (hN : 2 ≤ cN K z) (hl : z.1.2 ≤ 0)
    (hα : 0 < K.α) (hB : 0 ≤ K.B) (hb : 0 ≤ K.b) (ha : 0 ≤ K.a)
    (hH : x ≤ widthScale K.B K.α * cH K z) :
    livePhi K z ≤ (widthScale K.B K.α / x) ^ K.a * upperFactor K.B K.α K.b := by
  rw [livePhi,cE_eq]
  refine phi_le ha hα.le (Real.exp_pos _).le ?_ (liveJ_pos hz hα hB hb).le
    (liveJ_le hz hW hN hα hB hb)
  rw [Real.exp_sub,Real.exp_log hz.1]
  refine (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr hl) hz.1.le).trans ?_
  rw [div_le_div_iff₀ hz.1 hx,one_mul]
  exact hH

theorem ratio_bound_livePhi (hz : z ∈ liveRegion K) (hα : 0 < K.α)
    (hB : 0 ≤ K.B) (hb : 0 ≤ K.b) (ha : 0 ≤ K.a)
    {u : ℝ} (hu : 0 ≤ u) (hQ : u ≤ ratioQ K z) :
    u ^ K.a / 4 ≤ livePhi K z := by
  rw [livePhi,cE_eq]
  exact phi_ge ha hu hQ (liveJ_pos hz hα hB hb).le

theorem width_late {x : ℝ} (hz : z ∈ liveRegion K) (hα : 0 < K.α)
    (hB : 0 ≤ K.B) (hPL : x ≤ c1 K z - cL K z)
    (hH : widthScale K.B K.α * cH K z ≤ x) :
    2 < cA K z ∧ 2 * K.B / K.α ≤ cA K z := by
  have h : widthScale K.B K.α - 1 ≤ cA K z := by
    rw [cA,le_div_iff₀ hz.1,sub_mul,one_mul]
    unfold cH at *
    linarith
  have h4 := widthScale_ge hB hα
  constructor
  · linarith
  · unfold widthScale at h
    linarith

theorem livePhi_gen_le {x r C d : ℝ} (hz : z ∈ liveRegion K)
    (hu : cW K z < cR K z) (hv : cL K z < cW K z) (hN : 2 ≤ cN K z)
    (hPL : x ≤ c1 K z - cL K z) (hH : widthScale K.B K.α * cH K z ≤ x)
    (hα : 0 < K.α) (hα1 : K.α ≤ 1) (hq : 0 ≤ K.q) (hq4 : K.q ≤ 4)
    (hαd : K.α * (K.q / 4) ≤ d / 2) (hd : d = (2 + r) / 2) (hd0 : 0 ≤ d)
    (hB : 0 ≤ K.B) (hC : 0 ≤ C) (hb : 1 ≤ K.b) (hCb : C ≤ 2 * K.α * K.b)
    (hp : cp K z ≤ K.B)
    (hr : r - C * ((cR K z - cW K z) / (c2 K z - cW K z)) ≤ cq K z)
    (ha : ∀ J : ℝ, 0 < J → J ≤ 5 / 4 + K.b →
      K.a * (J ^ (1 - K.α) / 4 + J) ≤ K.α * d / 2) :
    InteractingSLE.Ito.itoGen (livePhi K) z (lamX K z) ≤ 0 := by
  have hcap : z ∈ capRegion K := ⟨sub_pos.mpr hu,hz.1,sub_pos.mpr hv,hz.2.2⟩
  obtain ⟨hA,hA'⟩ := width_late hz hα hB hPL hH
  rw [livePhi_gen hz hA]
  rw [← cZ_frac K hcap] at hr
  refine itoGen_phi_le K hcap hα hα1 hq hq4 hαd hd hd0 hp hB hC hr (Or.inr hb) hCb ?_
  have hb0 := zero_le_one.trans hb
  refine ha _ (region_pos K hcap hα hB hb0).2.2.2.2.2 ?_
  exact J_le_of_twoB hα hB hb0 (by linarith : 0 < cA K z) hA' hN (liveY_le hz hu.le)

end IGBlueprint.Lib.N10_1
