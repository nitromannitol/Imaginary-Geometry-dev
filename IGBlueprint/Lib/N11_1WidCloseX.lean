import IGBlueprint.Lib.N11_1FinClose
import IGBlueprint.Lib.N11_1WidClose
import IGBlueprint.Lib.N11_1WidDatX

/-! # Node 11.1 for wider gates: the means of two charts in a gate -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open IGBlueprint.Lib.N11_1FinDec hiding Van Van.casesOn Van.flip Van.grad Van.harm Van.le Van.mk
  Van.neg Van.nonneg Van.one_side Van.rail Van.rec Van.recOn Van.small hb_mb mb turn_mb
open IGBlueprint.Lib.Wid.N11_1FinDec
open QuantumZipper (H)

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ} {a a' : ℂ → ℝ}

variable {b b' : ℂ → ℝ} {B c : ℝ} {Bad Bad' : Finset ℝ} {h h' : ℝ → ℝ}

theorem mb_J : mb ⊆ box J 0 Hh := box_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) 0 Hh

/-- **The means differ by a bounded function which vanishes on the rails.** -/
theorem mn_bounded (hP : Rail P) (hP' : Rail P') (ha : Lft P a) (ha' : Lft P' a')
    (hb : Dat b B Bad h) (hb' : Dat b' B Bad' h') (hR : Rails P P' Bad Bad' h h' c) :
    Van (2 * B + 2 * |c| * KW) fun z => mn c P b a z - mn c P' b' a' z where
  harm z hz := (mn_harm hP ha hb z (mb_J hz)).sub (mn_harm hP' ha' hb' z (mb_J hz))
  le z hz := by
    have hx : |z.re| ≤ 18 / 5 := (abs_lt.2 hz.1).le.trans (by norm_num)
    have e1 := hb.le (P z) (hP.up z (mb_J hz))
    have e2 := hb'.le (P' z) (hP'.up z (mb_J hz))
    have e3 := mul_le_mul_of_nonneg_left (ha.le hP (mb_J hz) hx) (abs_nonneg c)
    have e4 := mul_le_mul_of_nonneg_left (ha'.le hP' (mb_J hz) hx) (abs_nonneg c)
    rw [← abs_mul] at e3 e4
    rw [mn, mn]
    refine (abs_sub _ _).trans ?_
    have e5 := abs_sub (b (P z)) (c * a z)
    have e6 := abs_sub (b' (P' z)) (c * a' z)
    linarith
  rail p hp hr := (mn_rail hP hP' ha ha' hb hb' hR (hp.trans (by norm_num)) hr).mono_left
    (nhdsWithin_mono _ mb_J)

end IGBlueprint.Lib.Wid.N11_1FinRail
