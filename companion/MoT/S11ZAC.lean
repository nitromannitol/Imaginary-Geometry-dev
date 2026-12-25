import MoT.S11ZAB
import MoT.S03S2A
import MoT.S05M6
import MoT.S11ZGB
import MoT.SrfGroup

/-!
# 11.Za, part C: the zoom is Borel, and is read from the field near the root

* `measurable_zoomScale`, `measurable_zoom`, `measurable_atRoot`: the three clauses of 11.Za1.
* `zoomScale_near`: the scale with the gauge radius `δ` only depends on the field on radius `δ`.
* `rescale_near`: the field in the chart `u ↦ ε u` on radius `R` only depends on the field on radius `δ`, if `ε R ≤ δ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA

open Anc

variable {γ : ℝ}

theorem size_near (s : Side) (δ : ℝ) {h h' : HField} (hh : near δ h = near δ h') :
    (Gauge.len s).size γ (Metric.ball 0 δ) h = (Gauge.len s).size γ (Metric.ball 0 δ) h' := by
  funext a
  rw [size_eq, size_eq, len_near le_rfl h, len_near le_rfl h', hh]

theorem zoomScale_near (s : Side) (δ b : ℝ) {h h' : HField} (hh : near δ h = near δ h') :
    zoomScale γ (.len s) δ b h = zoomScale γ (.len s) δ b h' := by
  unfold zoomScale; rw [size_near s δ hh]

theorem near_mono {δ r : ℝ} (hδ : δ ≤ r) {h h' : HField} (hh : near r h = near r h') : near δ h = near δ h' := by
  have hW : ballWin hWin δ ≤ ballWin hWin r := interior_mono fun _ hz => ⟨Metric.ball_subset_ball hδ hz.1, hz.2⟩
  have e : ∀ k : HField, near δ k = restrictField (ballWin hWin δ) (near r k) := fun k =>
    (S03S2.rest_rest hW (S11ZG.ballWin_le hWin r) k).symm
  rw [e, e, hh]

theorem mem_ballWin {r : ℝ} {z : ℂ} : z ∈ points (ballWin hWin r) ↔ ‖z‖ < r ∧ z ∈ points hWin := by
  have e : points (ballWin hWin r) = Metric.ball 0 r ∩ points hWin := (Metric.isOpen_ball.inter hWin.isOpen).interior_eq
  rw [e, mem_inter_iff, mem_ball_zero_iff]

theorem conf_near {ε R δ : ℝ} (hε : 0 < ε) (hR : ε * R ≤ δ) : Conf (mulChart ε) (ballWin hWin R) (ballWin hWin δ) where
  diff := (conf_mul_half hε).diff.mono (S11ZG.ballWin_le hWin R)
  inj := (conf_mul_half hε).inj.mono (S11ZG.ballWin_le hWin R)
  maps z hz := by
    obtain ⟨h1, h2⟩ := mem_ballWin.1 hz
    refine mem_ballWin.2 ⟨?_, (conf_mul_half hε).maps h2⟩
    show ‖(ε : ℂ) * z‖ < δ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact (mul_lt_mul_of_pos_left h1 hε).trans_le hR

theorem rescale_near {ε R δ : ℝ} (hε : 0 < ε) (hR : ε * R ≤ δ) (b : ℝ) {h h' : HField} (hh : near δ h = near δ h') :
    near R (rescale γ ε b h) = near R (rescale γ ε b h') := by
  have e : ∀ k : HField, near R (chg γ hWin (mulChart ε) k) = chg γ (ballWin hWin R) (mulChart ε) (near δ k) := fun k =>
    (S03S2.rest_chg γ (conf_mul_half hε) (S11ZG.ballWin_le hWin R) k).trans
      (S03S2.chg_rest γ (conf_near hε hR) (S11ZG.ballWin_le hWin δ) k).symm
  unfold rescale shift
  rw [S11ZG.near_add, S11ZG.near_add, e, e, hh]

/-! ## Measurability -/

theorem level_pos (s : Side) (b : ℝ) : 0 < ENNReal.ofReal (Real.exp (-(Gauge.len s).rate γ * b)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)

theorem zoomScale_pos (s : Side) (r b : ℝ) (h : HField) : 0 < zoomScale γ (.len s) r b h :=
  scale_pos (good_size s r h) (level_pos s b) ENNReal.ofReal_lt_top

theorem measurable_drop : Measurable fun q : ℝ × ℝ × HField => (q.1, q.2.2) := measurable_fst.prodMk measurable_snd.snd

theorem measurable_size (s : Side) (a : ℝ) :
    Measurable fun p : ℝ × HField => (Gauge.len s).size γ (Metric.ball 0 p.1) p.2 a := by
  have e : (fun p : ℝ × HField => (Gauge.len s).size γ (Metric.ball 0 p.1) p.2 a) = fun p => edgeLen γ (edgeR p.1) p.2 (bk s a) :=
    funext fun p => size_eq s p.1 p.2 a
  rw [e]
  exact measurable_len (measurable_bk s a)

theorem measurable_level (s : Side) :
    Measurable fun q : ℝ × ℝ × HField => ENNReal.ofReal (Real.exp (-(Gauge.len s).rate γ * q.2.1)) :=
  (measurable_snd.fst.const_mul _).exp.ennreal_ofReal

theorem measurable_zoomScale (s : Side) : Measurable fun q : ℝ × ℝ × HField => zoomScale γ (.len s) q.1 q.2.1 q.2.2 :=
  measurable_scale (Θ := ℝ × ℝ × HField) (A := fun q => (Gauge.len s).size γ (Metric.ball 0 q.1) q.2.2) (r := fun q => q.1)
    (m := fun q => ENNReal.ofReal (Real.exp (-(Gauge.len s).rate γ * q.2.1)))
    (fun a => Measurable.comp (g := fun p : ℝ × HField => (Gauge.len s).size γ (Metric.ball 0 p.1) p.2 a)
      (f := fun q : ℝ × ℝ × HField => (q.1, q.2.2)) (measurable_size s a) measurable_drop)
    measurable_fst (measurable_level s) (fun q => good_size s q.1 q.2.2) (fun q => level_pos s q.2.1) fun _ => ENNReal.ofReal_lt_top

theorem measurable_dil : Measurable fun q : HField × {ε : ℝ // 0 < ε} => chg γ hWin (mulChart (q.2 : ℝ)) q.1 := by
  refine S05M6.measurable_chg_family (F := fun (ε : {ε : ℝ // 0 < ε}) => mulChart ((ε : ℝ) : ℂ)) γ (fun ε => conf_mul_half ε.2) fun z _ => ?_
  exact (Complex.measurable_ofReal.comp measurable_subtype_coe).mul_const z

theorem measurable_zoom (s : Side) : Measurable fun q : ℝ × ℝ × HField => zoom γ (.len s) q.1 q.2.1 q.2.2 := by
  have h1 : Measurable fun q : ℝ × ℝ × HField => (⟨_, zoomScale_pos (γ := γ) s q.1 q.2.1 q.2.2⟩ : {ε : ℝ // 0 < ε}) :=
    (measurable_zoomScale s).subtype_mk
  have h2 := (measurable_dil (γ := γ)).comp ((measurable_snd.comp measurable_snd).prodMk h1)
  exact Lib.N25_2.measurable_shiftMap.comp (h2.prodMk (measurable_fst.comp measurable_snd))

theorem conf_add_half (x : ℝ) : Conf (fun z : ℂ => z + x) hWin hWin where
  diff := (differentiable_id.add_const _).differentiableOn
  inj := (add_left_injective (x : ℂ)).injOn
  maps z hz := by
    have h1 : 0 < z.im := hz
    show 0 < (z + (x : ℂ)).im
    simpa using h1

theorem measurable_atRoot : Measurable fun q : ℝ × HField => atRoot γ q.1 q.2 := by
  have h1 : Measurable fun q : HField × ℝ => chg γ hWin (fun z => z + q.2) q.1 :=
    S05M6.measurable_chg_family (F := fun (x : ℝ) (z : ℂ) => z + x) γ (fun x => conf_add_half x) fun z _ =>
      Complex.measurable_ofReal.const_add z
  exact h1.comp measurable_swap

end MoT.S11ZA
