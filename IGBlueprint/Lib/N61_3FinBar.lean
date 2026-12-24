import IGBlueprint.Lib.N61_3FinPth
import IGBlueprint.Lib.N49_1FinCha
import IGBlueprint.Lib.N60_4FinCvr

/-!
# Node 61.3: the bare word at the cut

`pW K W Y`: one mark of the weight `K - 6` at the gap `Y`. `bar_law`: read in the half-plane with the target `vY Y` it is the bare word.
`path_turn`: the path turns with the driver. `suffix_eq`: the rest of the path at a cut, in the coordinate of the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin.Rad (cw circ_eq cis_half)
open IGBlueprint.Lib.N40_2Rep (tw)
open IGBlueprint.Lib.N47_2Fin (Whole pathF map_ofFun roundIn_dth image_dth)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_1Fin (Cu)

variable {K W Y : ℝ}

/-- One mark at the gap `Y`. -/
def pW (K W Y : ℝ) : CircleWord := ⟨W, [(W + Y, K - 6, 0)]⟩
/-- The target of the bare word whose pole has the gap `Y`. -/
def vY (Y : ℝ) : ℂ := cis ((2 * π - Y) / 2)

theorem vY_mem (hY : Y ∈ Ioo 0 (2 * π)) : vY Y ∈ H ∧ (vY Y).arg = (2 * π - Y) / 2 :=
  cis_half ⟨by linarith [hY.2], by linarith [hY.1]⟩

theorem pW_gap (i : (pW K W Y).Idx) : (pW K W Y).gap i = Y := by
  have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
  subst hi
  show W + Y + 2 * π * ((0 : ℤ) : ℝ) - W = Y
  push_cast; ring

theorem wd_pole (hK : narrow K) (hY : Y ∈ Ioo 0 (2 * π)) : Wd K (pW K W Y) := by
  have hs : ∀ f : (pW K W Y).Idx → ℝ, ∑ i, f i = f ⟨0, Nat.one_pos⟩ := fun f => Fin.sum_univ_one (f : Fin 1 → ℝ)
  have hρ : (pW K W Y).ρ ⟨0, Nat.one_pos⟩ = K - 6 := rfl
  have hl : (pW K W Y).legal := by
    refine ⟨⟨fun i j _ => by rw [pW_gap, pW_gap], fun i => ?_⟩, fun x _ => ?_⟩
    · rw [pW_gap]; exact ⟨hY.1.le, hY.2.le⟩
    · rw [hs, hs, hρ]
      constructor <;> split_ifs <;> linarith [hK.1]
  refine ⟨fun i => ?_, fun i => by rw [pW_gap]; exact hY, by unfold CircleWord.total; rw [hs, hρ], N35_2Fin.exists_cls hl⟩
  have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
  subst hi
  show 2 * π * ((0 : ℤ) : ℝ) = 0
  push_cast; ring

theorem dr_bare (hY : Y ∈ Ioo 0 (2 * π)) : Dr (Word.bare.circular K (vY Y)) (tw (2 * π - (W + Y)) (pW K W Y)) := by
  rw [circ_eq, (vY_mem hY).2]
  have e1 : tw (2 * π - (W + Y)) (pW K W Y) = ⟨2 * ((2 * π - Y) / 2), [(2 * π, K - 6, 0)]⟩ := by
    unfold tw pW
    simp only [List.map_cons, List.map_nil]
    congr 1
    · ring
    · congr 2; ring
  rw [e1]
  exact (drop_one _ _ [] [(2 * π, K - 6, 0), (2 * ((2 * π - Y) / 2) + 2 * π, 0, 0)]).comp (drop_one _ _ [(2 * π, K - 6, 0)] [])

/-- **The bare word at the cut.** -/
theorem bar_law (h35 : Open35_3) (hK : narrow K) (W : ℝ) (hY : Y ∈ Ioo 0 (2 * π)) :
    (mg K (pW K W Y)).map (Uq K (vY Y) (2 * π - (W + Y))) = Word.bare.field K ∧
    ∀ᵐ y ∂mg K (pW K W Y), ∀ t, (radialTarget K Word.bare (vY Y) (Uq K (vY Y) (2 * π - (W + Y)) y)).W t = (JD K (pW K W Y) y).W t + (2 * π - (W + Y)) :=
  uq_law h35 hK (wd_pole hK hY) (N36_2Fin.bare_branching hK.1) (dr_bare hY) (vY_mem hY).1

/-! ### Paths -/

/-- The turn of the disc on the sphere. -/
def trn (c : ℝ) : SphereMap := atInfinity fun z => cis c * z

theorem trn_pt (c : ℝ) (z : ℂ) : trn c (pt z) = pt (cis c * z) := rfl

theorem trn_cont (c : ℝ) : Continuous (trn c) := by
  have hn : cis c ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_cis]; exact one_ne_zero)
  exact (Homeomorph.mulLeft₀ (cis c) hn).onePointCongr.continuous

theorem trn_trn (c d : ℝ) (x : Sph) : trn c (trn d x) = trn (c + d) x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (cis c * (cis d * z)) = pt (cis (c + d) * z); rw [N36_2Fin.Rad.cis_add, mul_assoc]

theorem trn_zero (x : Sph) : trn 0 x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (cis 0 * z) = pt z; rw [N36_2Fin.Rad.cis_zero, one_mul]

/-- **The path turns with the driver.** -/
theorem path_turn {r r' : Radial} {c : ℝ} (hr : Whole r) (h : ∀ t, r'.W t = r.W t + c) : r'.path = r.path.map (trn c) := by
  have e : r'.W = fun s => c + r.W s := funext fun s => (h s).trans (add_comm _ _)
  have h1 : r.path = Curve.ofFun (pathF r) := rfl
  have h2 : r'.path = Curve.ofFun (pathF r') := rfl
  rw [h1, h2, map_ofFun hr.cont_path (trn_cont c).continuousOn]
  refine N1_2.ofFun_congr fun u _ => ?_
  show (if u < 1 then pt (r'.tip (u / (1 - u)).toNNReal) else pt 0) = trn c (if u < 1 then pt (r.tip (u / (1 - u)).toNNReal) else pt 0)
  split_ifs with h3
  · rw [trn_pt]
    show pt (radialTip r'.W _) = _
    rw [e, N61_2Fin.tip_rot hr.cont (hr.gen _) c]; rfl
  · rw [trn_pt, mul_zero]

/-- **The rest of the path in the coordinate of the cut.** -/
theorem suffix_eq {a : OneCut} (h : Cu a) (hr : Whole (a.r.rest a.t)) :
    a.suffixPath.map (roundIn a.v) = (a.r.rest a.t).path.map (trn (-a.V)) := by
  have hv := h.v_mem
  have hT : ∀ x ∈ closure disc, trn (-a.V) x ∈ closure disc := fun x hx' => by
    induction x using OnePoint.rec with
    | infty => exact absurd hx' N47_2Fin.pole_cdisc
    | coe z =>
      show pt (cis (-a.V) * z) ∈ closure disc
      exact N47_2Fin.mem_cdisc.2 (by rw [norm_mul, norm_cis, one_mul]; exact N47_2Fin.mem_cdisc.1 hx')
  have hF : ∀ y, a.F y = trn a.V (roundIn a.v y) := fun y => rfl
  have hF2 : ∀ x ∈ closure disc, x ∈ a.F '' closure half := fun x hx => by
    refine ⟨diskToHalf a.v (trn (-a.V) x), by rw [← image_dth hv]; exact mem_image_of_mem _ (hT x hx), ?_⟩
    rw [hF, roundIn_dth hv (hT x hx), trn_trn, add_neg_cancel, trn_zero]
  have hsub : ∀ x ∈ (a.r.rest a.t).path.trace, roundIn a.v (InverseOn a.F (closure half) x) = trn (-a.V) x := fun x hx => by
    have hx' := N49_5Fin.path_sub hr hx
    have hmem := hF2 x hx'
    have h1 := (N14_1.inverseOn_spec hmem).2
    rw [hF] at h1
    have h2 := congrArg (trn (-a.V)) h1
    rwa [trn_trn, neg_add_cancel, trn_zero] at h2
  have hsub2 : ∀ x ∈ (a.r.rest a.t).path.trace, InverseOn a.F (closure half) x = diskToHalf a.v (trn (-a.V) x) := fun x hx => by
    have hx' := N49_5Fin.path_sub hr hx
    have hmem := hF2 x hx'
    rw [← hsub x hx, (N47_2Fin.dth_roundIn hv (N14_1.inverseOn_spec hmem).1).2]
  have hc : Continuous fun x => diskToHalf a.v (trn (-a.V) x) := (N59_2Fin.continuous_diskToHalf a.v hv).comp (trn_cont _)
  unfold OneCut.suffixPath
  rw [N60_4Fin.map_comp (hc.continuousOn.congr hsub2) ((N47_2Fin.continuousOn_roundIn hv).mono ?_)]
  · exact N60_4Fin.map_congr fun x hx => hsub x hx
  · rintro _ ⟨x, hx, rfl⟩
    exact (N14_1.inverseOn_spec (hF2 x (N49_5Fin.path_sub hr hx))).1

end IGBlueprint.Lib.N61_3Fin
