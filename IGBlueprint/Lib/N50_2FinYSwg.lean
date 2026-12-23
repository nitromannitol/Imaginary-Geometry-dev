import IGBlueprint.Lib.N50_2FinYSec
import IGBlueprint.Lib.N50_2FinZOnd

/-!
# Node 50.2, step `LowStep`: the index between two close points

`Rys.swing_arl`: each bounded lens on the left side of the walls of a point gives a scaled lens at the walls of a close point, with the same chart in the plane
up to the scale, and the branches of the arguments differ by a number of turns which is the same for all lenses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N50_2Fin.LastZ
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N29_11Fin (line Alt properLine)
open IGBlueprint.Lib.N34_5Fin (sheet_pos)
open IGBlueprint.Lib.N40_4Fin (LineP exists_calibrated)
open IGBlueprint.Lib.N36_2Fin (arl)

variable {l : Lens} {δ : ℂ} {R k : ℝ} {E E' F F' : PlaneRay} {d d' : ℤ}

theorem exists_scale {l : Lens} (hL : LiftOK l) : ∃ r : ℝ, 0 < r ∧ (dil l r).scaled := by
  have hd : DenseRange planeList := Classical.epsilon_spec (TopologicalSpace.exists_dense_seq ℂ)
  have hne : {i | planeList i ∈ l.physical}.Nonempty := by
    obtain ⟨i, hi⟩ := hd.exists_mem_open (N29_7Fin.physical_open l) ⟨_, mem_image_of_mem _ (hL.maps (show Complex.I ∈ H by show 0 < Complex.I.im; simp))⟩
    exact ⟨i, hi⟩
  obtain ⟨w, hw, hwe⟩ := Nat.sInf_mem hne
  obtain ⟨z, hz, rfl⟩ := hL.surj hw
  have hz0 : z ≠ 0 := fun h => by
    have : 0 < z.im := hz
    rw [h] at this; simp at this
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine ⟨‖z‖, hr, (‖z‖⁻¹ : ℝ) * z, ?_, ?_, ?_⟩
  · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
    have : 0 < z.im := hz
    rw [Complex.im_ofReal_mul]; positivity
  · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  · show Complex.exp ((dil l ‖z‖).liftMap _) = _
    rw [liftMap_dil, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
    exact hwe

/-- **A lens at the walls of a close point**, with one difference of the arguments for all lenses. -/
theorem _root_.IGBlueprint.Lib.N50_2Fin.LastZ.Rys.swing_arl (H₀ : Rys E E' F F' d d' δ R) : ∃ N : ℤ, ∀ (z z' : ℂ) (l : Lens), z = z' + δ →
    l.atWalls k (wl E E' d) .left → IsCompact (closure (points l.dom)) → closure (points l.dom) ⊆ Far δ → (∀ ζ ∈ closure (points l.dom), R + 1 / 2 ≤ ζ.re) →
    ∃ l' : Lens, l'.atWalls k (wl F F' d') .left ∧ l'.scaled ∧ points (l'.window z') = points (l.window z) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ ζ ∈ H, l'.project ζ + z' = l.project (r * ζ) + z ∧ arl l' ζ = arl l (r * ζ) + N * (2 * π) := by
  obtain ⟨o1, o2, -⟩ := pr_ok (k := k) H₀.nE H₀.nE' H₀.aE 0 .left
  obtain ⟨n, n', r, r', k1, k2, hd⟩ := H₀.lk
  obtain ⟨q1, q2, q3⟩ := pr_ok (k := k) H₀.nF H₀.nF' H₀.aF n .left
  obtain ⟨M, hM⟩ := k1.turn (properLine H₀.nE _) (properLine H₀.nF _)
  refine ⟨M - n, fun z z' l hz hl₀ hc hF hR => ?_⟩
  obtain ⟨hl, hcal⟩ := at_iff.1 hl₀
  obtain ⟨ok, τ, σ, hW⟩ := exists_walls o1.line o2.line hl.1 hl.2.2
  have hf : Frr l δ := ⟨hl.1, ok, hc, hF⟩
  have hi : (mv l δ).incident (pr k F F' d' n .left).1 (pr k F F' d' n .left).2 := by
    refine hf.incident_mv o1.line q1.line o2.line q2.line (r₀ := r) (r₁ := r') (R := R) ?_ ?_ hR hl
    · show LastZ.Lk (sheets _ _ _ _).pos (sheets _ _ _ _).pos _ _ _
      rw [sheet_pos0 H₀.nE, sheet_pos0 H₀.nF]; exact k1
    · show LastZ.Lk (sheets _ _ _ _).pos (sheets _ _ _ _).pos _ _ _
      rw [sheet_pos H₀.nE', sheet_pos H₀.nF']
      have := k2.shift (-d + (0 + 1))
      rwa [← line_shift, add_zero, show -d + (0 + 1) + n' = -d' + (n + 1) by omega] at this
  obtain ⟨m, hm⟩ := exists_calibrated q1 q2 q3 hi
  have hi' := incident_turnBy hi m
  obtain ⟨ok', τ', σ', hW'⟩ := exists_walls q1.line q2.line hi.1 hi.2.2
  obtain ⟨ok'', -⟩ := exists_walls q1.line q2.line hi'.1 hi'.2.2
  -- the calibration on the right bank
  have hmM : (m : ℝ) * (2 * π) = -(M * (2 * π)) := by
    have p1 : (sheets (Seed.flow k 0 0) (π / 2) E.sequence 0).pos = line E 0 := sheet_pos0 H₀.nE _ _ _
    have p2 : (sheets (Seed.flow k 0 0) (π / 2) F.sequence n).pos = line F n := sheet_pos0 H₀.nF _ _ _
    have w1 : ∀ x : ℝ, 0 < x → l.liftMap x = line E 0 (τ x) := fun x hx => by rw [← p1]; exact hW.right x hx
    have w2 : ∀ x : ℝ, 0 < x → LastZ.lam δ (l.liftMap x) = line F n (τ' x) := fun x hx => by
      rw [← p2, ← lift_mv]; exact hW'.right x hx
    have hlt : τ 1 < τ 2 := hW.rm (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 2 by norm_num) (by norm_num)
    have big : ∀ x : ℝ, R ≤ (l.liftMap x).re := fun x => by
      have := hR _ (hf.lift_mem (N29_7Fin.ofReal_clH x)); linarith
    obtain ⟨h1, h2⟩ := hM (τ 1) (τ 2) (τ' 1) (τ' 2) hlt (by rw [← w1 1 one_pos]; exact big 1) (by rw [← w1 2 two_pos]; exact big 2)
      (by rw [← w1 1 one_pos]; exact (w2 1 one_pos).symm) (by rw [← w1 2 two_pos]; exact (w2 2 two_pos).symm)
    have r1 : (1 : ℝ) ∈ Side.right.ray := N29_7Fin.mem_ray.1.2 (by norm_num)
    have r2 : (2 : ℝ) ∈ Side.right.ray := N29_7Fin.mem_ray.1.2 (by norm_num)
    have c1 := hcal.1 (τ 1) (by rw [o1.I]; trivial) (τ 2) (by rw [o1.I]; trivial) hlt 1 r1 2 r2 (hW.right 1 (by norm_num)) (hW.right 2 (by norm_num))
    have c2 := hm.1 (τ' 1) (by rw [q1.I]; trivial) (τ' 2) (by rw [q1.I]; trivial) h1 1 r1 2 r2 (hW'.right 1 (by norm_num)) (hW'.right 2 (by norm_num))
    rw [o1.arg] at c1
    rw [q1.arg] at c2
    have c1' : logSecants univ (line E 0) (τ 1) (τ 2) = l.turn (1 : ℝ) (2 : ℝ) + Side.right.select π 0 := by rw [← p1]; exact c1
    have c2' : logSecants univ (line F n) (τ' 1) (τ' 2) =
        l.turn (1 : ℝ) (2 : ℝ) + qt δ (l.liftMap (1 : ℝ)) (l.liftMap (2 : ℝ)) - m * (2 * π) + Side.right.select π 0 := by rw [← p2]; exact c2
    rw [c1', c2', ← w1 1 one_pos, ← w1 2 two_pos] at h2
    linarith
  -- the lens in the basic sheet
  set j := N36_2Fin.dl (turnBy (mv l δ) m) (-n) with hj
  have hjw : j.atWalls k (wl F F' d') .left := by
    have e0 : F.sequence = (F.addIndex 0).sequence := by rw [N26_1Fin.addIndex_zero]
    show j.incident (incidentPair k (wl F F' d') .left).1 (incidentPair k (wl F F' d') .left).2 ∧
      j.calibrated (incidentPair k (wl F F' d') .left).1 (incidentPair k (wl F F' d') .left).2
    rw [← pr_zero]
    have := N36_2Fin.move (l := turnBy (mv l δ) m) (E := F) (E' := F') (θ := π / 2) (θ' := -π / 2) (φ := π / 2) (φ' := -π / 2) (n := 0) (n' := -d')
      (m := 0) (m' := -d') (i := n) (i' := n + 1) (a := 0) (a' := 0 + 1) (j := -n) H₀.nF H₀.nF' (by ring) (by ring) (p := Seed.flow k 0 0)
      (by rw [← e0]; exact ⟨hi', hm⟩)
    rw [← e0] at this; exact this
  obtain ⟨g1, g2⟩ := at_iff.1 hjw
  obtain ⟨t1, t2, -⟩ := pr_ok (k := k) H₀.nF H₀.nF' H₀.aF 0 .left
  obtain ⟨okj, -⟩ := exists_walls t1.line t2.line g1.1 g1.2.2
  obtain ⟨ρ, hρ, hs⟩ := exists_scale okj
  have g3 := incident_dil hρ g1
  have hch : ∀ x ∈ closure half, j.chartAt z' x = l.chartAt z x := fun x hx => by
    rw [hj, N36_2Fin.chartAt_dl]; exact hf.chartAt_mv hz hx
  refine ⟨dil j ρ, at_iff.2 ⟨g3, N40_4Fin.calibrated_dil hρ g2⟩, hs, ?_, ρ, hρ, fun ζ hζ => ?_⟩
  · rw [win_eq, show (dil j ρ).dom = j.dom from rfl, ← win_eq, win_same hl.1 g1.1 hch]
  have hζ' : (ρ : ℂ) * ζ ∈ H := N36_2Fin.Scl.smul_H hρ hζ
  constructor
  · show Complex.exp ((dil j ρ).liftMap ζ) + z' = Complex.exp (l.liftMap (ρ * ζ)) + z
    have h1 : l.liftMap (ρ * ζ) ∈ Far δ := hF (subset_closure (ok.maps hζ'))
    rw [liftMap_dil]
    show j.project (ρ * ζ) + z' = _
    rw [hj, N36_2Fin.project_dl]
    show Complex.exp ((mv l δ).liftMap (ρ * ζ)) + z' = _
    rw [lift_mv, exp_lam h1, hz]; ring
  · rw [arl_dil g1.1 g3.1 hρ hζ, hj, arl_dl ok'' _ hζ', arl_turnBy hi.1 m hζ', arl_mv hf hζ', hmM]
    push_cast; ring

end IGBlueprint.Lib.N50_2Fin.LowY
