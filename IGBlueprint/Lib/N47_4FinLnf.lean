import IGBlueprint.Lib.N47_4FinDvt
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 47.4: the launch of the nearby cell sees the same field

`field_form`: the field of a cell as one pullback. `mate`: the launch of the nearby cell. `Near.loc_eq`: near the start its local field is the local field of the
first cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_3Nest (semiNest)

variable {K : ℝ} {w : Word} {u : ℂ} {y : BankPair} {t : Sph} {R Q : RoundCell} {T' : Chamber} {r m : ℝ}

theorem jn_uni : Uni Jn := ⟨fun z hz => (jn_deriv fun e => by rw [e] at hz; exact lt_irrefl (0 : ℝ) hz).differentiableAt.differentiableWithinAt,
  fun z _ v _ e => by have := congrArg Jn e; rwa [Jn_Jn, Jn_Jn] at this, fun _ hz => Jn_H hz⟩

theorem jn_arg {z : ℂ} (hz : z ∈ H) : (Jn z).arg = π - z.arg := by
  have hz0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0 : ℝ) hz
  have hpi := Real.pi_pos
  have h1 : ArgOf (π - z.arg) (Jn z) := by
    have h2 : ArgOf π (-1 : ℂ) := by
      refine ⟨by norm_num, ?_⟩
      unfold cis
      rw [Complex.exp_pi_mul_I]; simp
    have h3 := N25_6Fin.argOf_mul h2 (N25_6Fin.argOf_inv (argOf_arg hz0))
    rwa [neg_one_mul, ← sub_eq_add_neg] at h3
  obtain ⟨k, hk⟩ := N27_1Fin.argOf_diff (argOf_arg h1.1) h1
  have a1 : 0 < z.arg := (Complex.arg_nonneg_iff.2 (show (0 : ℝ) < z.im from hz).le).lt_of_ne fun e => by
    have h4 := (Complex.arg_eq_zero_iff.1 e.symm).2
    exact absurd h4 (ne_of_gt hz)
  have a2 := Complex.arg_mem_Ioc z
  have a3 := Complex.arg_mem_Ioc (Jn z)
  have a4 : 0 ≤ (Jn z).arg := Complex.arg_nonneg_iff.2 (show (0 : ℝ) < (Jn z).im from Jn_H hz).le
  unfold fullTurn at hk
  have b3 : -1 < (k : ℝ) := by nlinarith [a2.2, a3.2]
  have b4 : (k : ℝ) < 1 := by nlinarith [a2.2, a3.2]
  have b7 : -1 < k := by exact_mod_cast b3
  have b8 : k < 1 := by exact_mod_cast b4
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact hk

theorem cont_argH : ContinuousOn Complex.arg H := fun z hz =>
  (Complex.continuousAt_arg (Or.inr (ne_of_gt (show (0 : ℝ) < z.im from hz)))).continuousWithinAt

/-- The additive term of the field of a cell. -/
def adt (R : RoundCell) (k : ℝ) (z : ℂ) : ℝ := chi k * R.arg (Jn z) + chi k * (π - 2 * z.arg)

theorem adt_cont (hR : Crt R u) (k : ℝ) : ContinuousOn (adt R k) H :=
  (continuousOn_const.mul (hR.lim.1.1.comp Jn_cont' fun _ hz => Jn_H hz)).add (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul cont_argH)))
where
  Jn_cont' : ContinuousOn Jn H := jn_uni.hol.continuousOn

/-- **The field of a cell as one pullback.** -/
theorem field_form (hR : Crt R u) (hU : Uni (localCoord (R.chart u))) (g : HField) :
    R.field K u g = pullAdd hWin (localCoord (R.chart u) ∘ Jn) (adt R (dual K)) (-(centeredOut (dual K) g)) := by
  have h1 : -(coordField hWin (localCoord (R.chart u)) R.arg (chi (dual K)) (centeredOut (dual K) g) : HField) =
      pullAdd hWin (localCoord (R.chart u)) (fun z => chi (dual K) * R.arg z) (-(centeredOut (dual K) g)) := by
    rw [N34_5FinDsk.pull_neg (V := hWin) (U := hWin) (b := fun z => chi (dual K) * R.arg z) hU.hol hU.inj hU.map (continuousOn_const.mul hR.lim.1.1)]
    unfold coordField
    simp only [neg_mul]
  show pullAdd hWin (fun z => -z⁻¹) (fun z => chi (dual K) * (π - 2 * z.arg)) (-(coordField hWin (localCoord (R.chart u)) R.arg (chi (dual K)) (centeredOut (dual K) g))) = _
  rw [h1]
  exact N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) hU.hol hU.inj hU.map (continuousOn_const.mul hR.lim.1.1) (g := Jn) jn_uni.hol jn_uni.inj jn_uni.map
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul cont_argH))) _

/-- The launch of the nearby cell. -/
def mate (K : ℝ) (R Q : RoundCell) : Launch := ⟨Q.b.innerWord K, atInfinity (Inv' (chg R.f Q.f)), lft R Q⟩

theorem mate_loc : localCoord (mate K R Q).embed = Inv' (chg R.f Q.f) := rfl

theorem points_semi (ρ : ℝ) : points (semiNest ρ).outer.inside = halfDisk (3 * ρ) ∧ points (semiNest ρ).middle.inside = halfDisk (2 * ρ) :=
  ⟨N54_1Fin.points_hCap _, N54_1Fin.points_hCap _⟩

variable (N : Near K w u y t R T' Q r m)
include N

theorem Near.loc_val {z : ℂ} (hz : z ∈ Ann r) : localCoord (R.chart u) z = localCoord (Q.chart u) (chg R.f Q.f z) := congrArg value (N.tail.fac z hz)

/-- **The local fields agree.** -/
theorem Near.loc_eq (hK : 0 < K) (hR : Crt R u) (hQ : Crt Q u) (hRu : Uni (localCoord (R.chart u))) (hQu : Uni (localCoord (Q.chart u))) {ρ : ℝ} (hρ : 0 < ρ)
    (h3 : 3 * ρ < m⁻¹) (v : Word) (g : HField) :
    (N37_3.idLaunch v).localField (semiNest ρ) K (R.field K u g) = (mate K R Q).localField (semiNest ρ) K (Q.field K u g) := by
  have hN := N6_3Nest.semiNest_valid hρ
  have hs2 : halfDisk (2 * ρ) ⊆ halfDisk m⁻¹ := N54_1Fin.halfDisk_mono (by linarith)
  have hs3 : halfDisk (2 * ρ) ⊆ QuantumZipper.Hbar ∩ Metric.ball (0 : ℂ) m⁻¹ := fun z hz => ⟨(show (0 : ℝ) < z.im from hz.1).le, (hs2 hz).2⟩
  have hP : points (semiNest ρ).middle.inside = halfDisk (2 * ρ) := (points_semi ρ).2
  have hsub : (semiNest ρ).middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1
  have hUR : Uni (localCoord (R.chart u) ∘ Jn) := ⟨hRu.hol.comp jn_uni.hol jn_uni.map, hRu.inj.comp jn_uni.inj jn_uni.map, hRu.map.comp jn_uni.map⟩
  have hUQ : Uni (localCoord (Q.chart u) ∘ Jn) := ⟨hQu.hol.comp jn_uni.hol jn_uni.map, hQu.inj.comp jn_uni.inj jn_uni.map, hQu.map.comp jn_uni.map⟩
  rw [N37_3.localField_id hN, field_form hR hRu, field_form hQ hQu,
    N21_2.restrictField_pullAdd (U := hWin) hsub hUR.hol hUR.inj hUR.map (adt_cont hR _)]
  obtain ⟨b1, b2, b3, b4, -⟩ := N.bdry
  rw [Complex.ofReal_zero] at b1 b2 b3 b4
  show _ = pullAdd (semiNest ρ).middle.inside (Inv' (chg R.f Q.f)) (fun z => -chi K * lft R Q z) _
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) hUQ.hol hUQ.inj hUQ.map (adt_cont hQ _) (g := Inv' (chg R.f Q.f))
    (by rw [hP]; exact b1.mono hs2) (by rw [hP]; exact N.inj_inv.mono hs3)
    (by rw [hP]; exact fun z hz => b4 (hs2 hz)) (by rw [hP]; exact continuousOn_const.mul ((N.lft_lift hR hQ).1.mono hs2))]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) fun z hz => ?_
  · rw [hP] at hz
    have h0 := halfDisk_ne hz
    show localCoord (R.chart u) (Jn z) = localCoord (Q.chart u) (Jn (Inv' (chg R.f Q.f) z))
    rw [inv_eq h0, Jn_Jn]
    exact N.loc_val (N.mem_ann ⟨subset_closure (N.disk (hs2 hz)).1, (N.disk (hs2 hz)).2⟩)
  · rw [hP] at hz
    have h0 := halfDisk_ne hz
    obtain ⟨hξ, hξm⟩ := N.disk (hs2 hz)
    have hφ := N.up hξ hξm
    show adt R (dual K) z = adt Q (dual K) (Inv' (chg R.f Q.f) z) + -chi K * lft R Q z
    unfold adt lft
    rw [inv_eq h0, Jn_Jn, jn_arg hφ, N57_2Fin.chi_dual hK]
    have h4 := jn_arg hz.1
    have h5 : z.arg = π - (Jn z).arg := by linarith
    rw [h5]
    ring

end IGBlueprint.Lib.N47_4Fin
