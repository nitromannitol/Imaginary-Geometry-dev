import MoT.S11M1B
import MoT.S11M1D
import MoT.S03S2A
import MoT.Anc11Slit
import MoT.S07A
import MoT.SrfGroup

/-!
# 11.M1, part F: the field `H` for one sample

`H = F_{0,T}^* (G - θ_* log|z|)` is the slit field at time `s` of the pinned field at time `s`, plus a function of the landing point
`F_{0,s}(z)` which is continuous on `ℍ`. This does not use that `T` is a collision.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (revMap zeroMinus zeroPlus)
open MoT.S07A (FRev)
open MoT.S03S2 (reg_add reg_congr loc_cont chg_add chg_congr')
open scoped NNReal ENNReal

namespace MoT.S11M1

/-- The mean of Lemma 7.1 with the gap `x`. -/
abbrev mn (γ r x : ℝ) : ℂ → ℝ := Anc6.Frame.half.mean γ r 0 (x : ℂ)

theorem log_cont (x : ℝ) : ContinuousOn (fun z : ℂ => Real.log ‖z - x‖) (points hWin) := by
  refine (continuous_id.sub continuous_const).norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 fun h => ?_
  have h1 : (0 : ℝ) < z.im := hz
  have h2 : z = (x : ℂ) := sub_eq_zero.1 h
  rw [h2, Complex.ofReal_im] at h1
  exact lt_irrefl _ h1

theorem log_cont0 : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) := by simpa using log_cont 0

theorem mn_cont (γ r x : ℝ) : ContinuousOn (mn γ r x) (points hWin) := by
  have h1 : ContinuousOn (fun z : ℂ => 2 / γ * Real.log ‖z‖ - r / γ * Real.log ‖z - x‖) (points hWin) :=
    (continuousOn_const.mul log_cont0).sub (continuousOn_const.mul (log_cont x))
  refine h1.congr fun z _ => ?_
  simp [mn, Anc6.Frame.mean]

variable {γ w T s : ℝ} {u W : ℝ → ℝ}

theorem conf_FRev (hu : ContinuousOn u (Icc 0 T)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : Conf (FRev u a b) hWin hWin := by
  obtain ⟨V, hV, h⟩ := S07A.exists_ext hu (ha.trans (hab.trans hb))
  rw [S07A.FRev_congr h ha hab hb]
  obtain ⟨h1, h2, h3⟩ := S10.slit_conf (W := fun r => V (a + r) - V a) (S07A.cont_inc hV a) (sub_nonneg.2 hab)
  exact ⟨h1, h2, h3⟩

/-- `H` at the time `s`. -/
theorem field_split (hu : ContinuousOn u (Icc 0 T)) (hs : 0 ≤ s) (hsT : s ≤ T) (e : EqOn W (fun r => u r - u 0) (Icc 0 s)) (r x y : ℝ)
    (ρ : Test hWin) (G : HField) : ∃ v : ℂ → ℝ, ContinuousOn v (points hWin) ∧
      chg γ hWin (FRev u 0 T) (Anc.fieldK γ w G) =
        S10.slitField γ W s (pinned ρ (mn γ r x) (chg γ hWin (FRev u s T) (G + regular hWin (mn γ r y)))) +
          regular hWin fun z => v (revMap W s z) := by
  have hT : 0 ≤ T := hs.trans hsT
  have c1 : Conf (FRev u 0 s) hWin hWin := conf_FRev hu le_rfl hs hsT
  have c2 : Conf (FRev u s T) hWin hWin := conf_FRev hu hs hsT le_rfl
  have c3 : Conf (FRev u 0 T) hWin hWin := conf_FRev hu le_rfl hT le_rfl
  have hcomp : EqOn (FRev u s T ∘ FRev u 0 s) (FRev u 0 T) (points hWin) := (S07A.reverse_comp hu le_rfl hs hsT le_rfl).2
  have hrev : FRev u 0 s = revMap W s := by
    funext z
    unfold FRev
    rw [sub_zero]
    refine QuantumZipper.ReverseFlow.revMap_congr_drive _ fun t ht => ?_
    simp only [zero_add]; exact (e ht).symm
  set h := chg γ hWin (FRev u s T) (G + regular hWin (mn γ r y)) with hh
  set c : ℝ := (h - regular hWin (mn γ r x)) ρ with hc
  -- the terminal difference
  let k : ℂ → ℝ := fun z => -Anc.thetaS γ w * Real.log ‖z‖ - mn γ r y z
  have hk : ContinuousOn k (points hWin) := (continuousOn_const.mul log_cont0).sub (mn_cont γ r y)
  have e1 : Anc.fieldK γ w G = (G + regular hWin (mn γ r y)) + regular hWin k := by
    rw [Anc.fieldK, add_assoc, ← reg_add (loc_cont (mn_cont γ r y)) (loc_cont hk)]
    congr 2; funext z; simp only [k]; ring
  -- the difference at the time `s`
  let m : ℂ → ℝ := fun z => c + (mn γ r x z - S10.logMean γ z)
  have hlm : ContinuousOn (S10.logMean γ) (points hWin) := continuousOn_const.mul log_cont0
  have hm : ContinuousOn m (points hWin) := continuousOn_const.add ((mn_cont γ r x).sub hlm)
  have e2 : h = (pinned ρ (mn γ r x) h + regular hWin (S10.logMean γ)) + regular hWin m := by
    rw [add_assoc, ← reg_add (loc_cont hlm) (loc_cont hm)]
    have h1 : (fun z => S10.logMean γ z + m z) = fun z => c + mn γ r x z := by funext z; simp only [m]; ring
    have h2 : regular hWin (fun z => c + mn γ r x z) = regular hWin (fun _ => c) + regular hWin (mn γ r x) :=
      reg_add (loc_cont continuousOn_const) (loc_cont (mn_cont γ r x))
    rw [h1, h2]
    refine S03S2.fext fun φ => ?_
    have h3 : pinned ρ (mn γ r x) h φ = (h φ - regular hWin (mn γ r x) φ) + -c * ∫ z, φ z := S03F1.shift_eval _ _ _
    have h4 : regular hWin (fun _ => c) φ = c * ∫ z, φ z := by
      rw [S03S2.reg_apply (loc_cont continuousOn_const), integral_const_mul]
    rw [S03S2.add_app, S03S2.add_app, h3, h4]; ring
  have a1 : chg γ hWin (FRev u 0 T) (Anc.fieldK γ w G) = chg γ hWin (FRev u 0 s) h + regular hWin fun z => k (FRev u 0 T z) := by
    rw [e1, chg_add γ c3 _ hk, hh, chg_comp γ c2 c1, chg_congr' γ hcomp]
  have a2 : chg γ hWin (FRev u 0 s) h = S10.slitField γ W s (pinned ρ (mn γ r x) h) + regular hWin fun z => m (FRev u 0 s z) := by
    conv_lhs => rw [e2]
    rw [chg_add γ c1 _ hm, hrev, S10.slitField]
  have hv : ContinuousOn (fun z => m z + k (FRev u s T z)) (points hWin) :=
    hm.add (hk.comp c2.diff.continuousOn c2.maps)
  refine ⟨fun z => m z + k (FRev u s T z), hv, ?_⟩
  have g1 : ContinuousOn (fun z => m (FRev u 0 s z)) (points hWin) := hm.comp c1.diff.continuousOn c1.maps
  have g2 : ContinuousOn (fun z => k (FRev u 0 T z)) (points hWin) := hk.comp c3.diff.continuousOn c3.maps
  rw [a1, a2, add_assoc, ← reg_add (loc_cont g1) (loc_cont g2)]
  congr 1
  refine reg_congr fun z hz => ?_
  have h1 : FRev u s T (FRev u 0 s z) = FRev u 0 T z := hcomp hz
  simp only [← hrev, h1]

/-- **One sample.** -/
theorem one_sample (hu : ContinuousOn u (Icc 0 T)) (hs : 0 < s) (hsT : s < T) (hW : Continuous W) (hW0 : W 0 = 0) (hu0 : u 0 = 0)
    (e : EqOn W u (Icc 0 s)) {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 T)) (hneg : ∀ t ∈ Icc 0 s, V t < u t)
    (hVe : ∀ t ∈ Icc 0 s, V t = -1 - 2 * ∫ x in (0 : ℝ)..t, (V x - u x)⁻¹) {r x y : ℝ} {ρ : Test hWin} {G : HField}
    (hg : SlitGood γ W s (S10.slitField γ W s (pinned ρ (mn γ r x) (chg γ hWin (FRev u s T) (G + regular hWin (mn γ r y))))))
    {t : ℝ} (ht : 0 < t) (hts : t < s) :
    -1 < zeroMinus u t ∧ zeroMinus u t < 0 ∧ 0 < zeroPlus u t ∧
      qLenOn γ {-1, 0}ᶜ (chg γ hWin (FRev u 0 T) (Anc.fieldK γ w G)) (Icc (zeroMinus u t) 0) =
        qLenOn γ {-1, 0}ᶜ (chg γ hWin (FRev u 0 T) (Anc.fieldK γ w G)) (Icc 0 (zeroPlus u t)) := by
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hsT.le
  have hut : EqOn W u (Icc 0 t) := e.mono (Icc_subset_Icc le_rfl hts.le)
  rw [← QuantumZipper.F2.zeroMinus_congr_drive hut, ← QuantumZipper.F2.zeroPlus_congr_drive hut]
  have hx : -1 < zeroMinus W s := by
    refine force_left hW hW0 hs hg.hull (Z := fun t => V t - u t) ((hV.sub hu).mono hsub) (by norm_num) fun t ht => ⟨(sub_neg.2 (hneg t ht)).ne, ?_⟩
    have h1 : ∫ r in (0 : ℝ)..t, 2 / (V r - u r) = 2 * ∫ x in (0 : ℝ)..t, (V x - u x)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]; simp only [div_eq_mul_inv]
    rw [h1, e ht, hVe t ht]; ring
  have hgeo := S10.slit_points hW hW0 hs hg.hull (t := t) ⟨ht, hts.le⟩
  have ham := QuantumZipper.B5.strictAntiOn_zeroMinus hW hW0 hs hg.hull ⟨ht.le, hts.le⟩ ⟨hs.le, le_rfl⟩ hts
  obtain ⟨v, hv, h1⟩ := field_split (γ := γ) (w := w) hu hs.le hsT.le (W := W) (fun t ht => by simp only [hu0, sub_zero]; exact e ht) r x y ρ G
  refine ⟨hx.trans ham, hgeo.1, hgeo.2.1, ?_⟩
  rw [h1]
  exact add_landing hW hW0 hs hg hv hx ht hts

end MoT.S11M1
