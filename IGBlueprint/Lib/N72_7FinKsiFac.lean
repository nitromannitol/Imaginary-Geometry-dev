import IGBlueprint.Lib.N72_7FinKsiDefs
import IGBlueprint.Lib.N72_7FinKsiThr

/-!
# Node 72.7, `SideP`: the almost sure facts of a candidate

`Fac`: the left walk does not touch the line right of the root or of the start; its program visits the line in order, and runs along the line after its landing (`LineP`); the right
walk contains no segment of the rest of the line. `fac_ae`: this holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (dual_flowing fit_mono side_sub)
open IGBlueprint.Lib.N72_5Fin (Chd WalkTests Full bs bs_valid lp_valid lp_permits lc chd_ae)
open IGBlueprint.Lib.N72_2Fin.Ch (slit_ae slit_state slit_path)
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc)
open IGBlueprint.Lib.N72_7Fin.Fot (far far_open)

variable {K : ℝ} {d : Candidate}

/-- The line left of the root. -/
def nah (d : Candidate) : Set ℝ := {y | y + d.x < 0}

theorem nah_open (d : Candidate) : IsOpen (nah d) := isOpen_lt (continuous_id.add continuous_const) continuous_const

theorem right_low (hK : 4 < K) (he : d.e = pole) : Low (dual K) (bs d K (Wc K)) Side.right.θ (nah d) := by
  intro s y hy hJ hc
  cases s with
  | right => rw [wc_rgt hK he hJ]; unfold avoid; linarith [(dual_flowing hK).1]
  | left =>
    refine wc_low hK he ?_ hJ
    show -(1 : ℝ) * π / 2 < π / 2
    linarith [Real.pi_pos]

/-- **The facts of a candidate.** -/
structure Fac (K : ℝ) (S : WalkTests) (g : HField) (d : Candidate) : Prop extends Chd K S (Wc K) g d where
  miss : ∀ x : ℝ, x ≠ 0 → realPt x ∈ (d.walks K (Wc K) g .left).trace → (d.slit K (Wc K) g).state.chart (realPt x) ∉ realPt '' far d .left
  inc : Inc (lc d K (Wc K) g .left).run
  thin : Thin (nah d) ((d.slit K (Wc K) g).state.chart '' (d.walks K (Wc K) g .right).trace)
  runs : ∀ c₀ ∈ Ico (0 : ℝ) 1, (lc d K (Wc K) g .left).part 0 c₀ = (d.slit K (Wc K) g).state.past → Runs (lc d K (Wc K) g .left) d.x c₀

theorem fac_ae (h42 : N72_2Fin.Open42_2L) (hL : LineP) (hK : 4 < K) (he : d.e = pole) (hd : d.valid K (Wc K)) {S : WalkTests} (hS : Full (dual K) S) :
    ∀ᵐ g ∂(Wc K).field K, d.available K (Wc K) g → Fac K S g d := by
  have hk := dual_flowing hK
  have hleg : N72_2Fin.Ch.Leg d (Wc K) := ⟨wc_legal hK, he⟩
  have h3 := fun s => ae_path hk (bs_valid d K (Wc K)) (lp_valid hd s) (lp_permits hK hleg hd s)
  filter_upwards [chd_ae h42 hK hleg hd hS, slit_ae hK hleg hd (slit_state hK hleg hd), slit_ae hK hleg hd (ae_all_iff.2 fun s => slit_path hK hleg hd s),
    slit_ae hK hleg hd (ae_all_iff.2 h3), hL h42 K hK d he hd] with g h1 h2 h4 h5 h6 ha
  have hc := h1 ha
  have hfit := fun s => fit_mono (h2.live hc.dn).1 fun i hi => List.mem_append_right _ (side_sub s i hi)
  refine ⟨hc, fun x hx hm => ?_, ?_, ?_, h6 ha⟩
  · exact Fot.Mis.run_miss hk (bs_valid d K (Wc K)) (far_open d .left) (wc_big hK he hd) (hfit .left) (h4 .left hc.dn) _ x hx hm
  · have h7 := result_eq hk (lp_valid hd .left).2.2 (h5 .left)
    show Inc (Outward.result (dual K) (bs d K (Wc K)) (N72_5Fin.lp d .left) (N47_2Fin.slitField d K g)).state.past.run
    rw [h7]
    exact ((h5 .left).st _).tame.inc
  · exact run_thin hk (bs_valid d K (Wc K)) (nah_open d) (right_low hK he) (hfit .right) (h4 .right hc.dn) _

end IGBlueprint.Lib.N72_7Fin.Ksi
