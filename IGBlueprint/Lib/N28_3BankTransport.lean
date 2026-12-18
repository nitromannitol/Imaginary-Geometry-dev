import IGBlueprint.Lib.N28_3SelectedLine
import IGBlueprint.Lib.N29_1BankIncrement
import IGBlueprint.Lib.N29_1BankPartition
import IGBlueprint.Lib.N29_1ScaledRepresentative
import IGBlueprint.Lib.N29_2ActualShift
import IGBlueprint.Lib.N29_1RelativePointwise

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- The real bank agreement through a dyadic capacity interval is valid on
the actual entrance pairs, independently of any field determination.
The finite partition is chosen according to the observed driver path. -/
theorem ae_cut_bank_limits_equal {p : Seed} (hp : p.good) {u v : PlanePair p → ℝ}
    (hends : ∀ᵐ x ∂entrance p,
      Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => cutBankRead p x.1 (Real.log 2) x.2.rep n) atTop (𝓝 (v x))) :
    ∀ᵐ x ∂entrance p, u x = v x := by
  choose R hRm hRe using fun s n => exists_measurable_cutBankRead p s n
  obtain ⟨ε,hε,τ,hτ,hInc⟩ := short_bank_increment_inMeasure hp R hRm hRe
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let P := entrance p
  let E := fun m => bankPartitionEvent (p := p) c ε τ m
  let V := fun n (x : PlanePair p) => R c n (x.1,x.2.rep)
  let U := fun n (x : PlanePair p) => R 0 n (x.1,x.2.rep)
  haveI := N24_5.isProb_entrance hp
  have hE (m : ℕ) : MeasurableSet (E m) := measurableSet_bankPartitionEvent c ε τ m
  have hcanon := (N24_5.isEntrance hp).2.2.1
  have hcover : ∀ᵐ x ∂P, ∃ m, x ∈ E m := by
    filter_upwards [hcanon] with x hx
    exact exists_bankPartitionEvent hc hε hτ (N24_5.continuous_U_of_generated (fun t => (hx.2 t).1))
  have hUV : ∀ᵐ x ∂P, Tendsto (fun n => U n x) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => V n x) atTop (𝓝 (v x)) := by
    filter_upwards [hends,hcanon] with x hx hcan
    have he : x.1.generated := fun t => (hcan.2 t).1
    exact ⟨hx.1.congr' (Eventually.of_forall fun n => (hRe 0 n x.1 he x.2.rep).symm),
      hx.2.congr' (Eventually.of_forall fun n => (hRe c n x.1 he x.2.rep).symm)⟩
  have hlocal (m : ℕ) : ∀ᵐ x ∂P.restrict (E m), u x = v x := by
    let Z := fun n j (x : PlanePair p) => R (bankPartition c m j) n (x.1,x.2.rep)
    by_cases hw : c/(m+1 : ℕ) ≤ τ
    · have hz (j : ℕ) (hj : j < m+1) : TendstoInMeasure (P.restrict (E m))
          (fun n x => Z n (j+1) x-Z n j x) atTop (fun _ => 0) := by
        have hs := (bankPartition_mem hc.le (m := m) (j := j) hj.le).1
        have hgap := bankPartition_gap c m j
        have ht : bankPartition c m j < bankPartition c m (j+1) := by
          have hp' : 0 < c/(m+1 : ℕ) := by positivity
          linarith
        refine hInc (E m) hs ht (hgap.trans_le hw) ?_
        filter_upwards [ae_restrict_mem (hE m),ae_restrict_of_ae hcanon] with x hx hcan
        exact fun t ht' => bankPartitionEvent_osc hx (N24_5.continuous_U_of_generated (fun r => (hcan.2 r).1)) hj ht'
      have hh := tendstoInMeasure_telescoping (m+1) hz
      have ht : TendstoInMeasure (P.restrict (E m)) (fun n x => V n x-U n x) atTop (fun _ => 0) := by
        simpa only [Z,bankPartition_end,bankPartition_zero,U,V] using hh
      obtain ⟨ns,hns,hns'⟩ := ht.exists_seq_tendsto_ae
      filter_upwards [ae_restrict_of_ae hUV,hns'] with x hx h'
      have hl := tendsto_nhds_unique ((hx.2.sub hx.1).comp hns.tendsto_atTop) h'
      linarith
    · have hEmpty : E m = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => hw hx.1
      rw [hEmpty,Measure.restrict_empty,ae_zero]
      simp
  have hall : ∀ᵐ x ∂P, ∀ m, x ∈ E m → u x = v x :=
    ae_all_iff.2 fun m => (ae_restrict_iff' (hE m)).1 (hlocal m)
  have hEq : ∀ᵐ x ∂P, u x = v x := by
    filter_upwards [hall,hcover] with x hx ⟨m,hm⟩
    exact hx m hm
  exact hEq

/-- Shift the actual sampled ray and regular field together. The late bank
limit, after dilation and height normalization, is read at the new zero cut. -/
theorem dyadic_pair_bank_limits {p : Seed} (hp : p.good)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) (J : PlanePair p → ℤ)
    (hlim : ∀ᵐ x ∂entrance p, Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r))) :
    ∀ᵐ x ∂entrance p,
      Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r)) ∧
      Tendsto (fun n => cutBankRead p x.1 (Real.log 2) x.2.rep n) atTop
        (𝓝 (((J (dyadicJoint p x) : ℝ)+(scaledOffset p x.2 : ℝ))*p.r+
          (fracTurn (x.1.U (Real.log 2))-x.1.U (Real.log 2))*(p.r/fullTurn))) := by
  let c := Real.log 2
  let D := dyadicField p
  have hLate := ae_of_ae_map (p := fun x : PlanePair p =>
      Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r)))
    hInv.1 (by rw [hInv.2]; exact hlim)
  have hcanon := (N24_5.isEntrance hp).2.2.1
  filter_upwards [hlim,hLate,hcanon] with x h0 h1 hcan
  let e := x.1
  let y := x.2
  let e' := e.viewedAt c
  have he : e.generated := fun t => (hcan.2 t).1
  have he' := N24_5Scale.viewedAt_generated c he
  have hN' : e'.normalized := by
    unfold PlaneRay.normalized
    change fracTurn (e.U c) + (e.U (0+c)-e.U c) = _
    rw [zero_add,sub_self,add_zero]
    have hU : e'.U 0 = fracTurn (e.U c) := by simp [e',PlaneRay.viewedAt]
    rw [hU]
    exact (N24_5Scale.fracTurn_congr (N24_5Scale.cis_fracTurn (e.U c))).symm
  refine ⟨h0,?_⟩
  let G := scaledRepresentative p y
  let m := scaledOffset p y
  have hscale : G = pullAdd ⊤ (fun z : ℂ => (Real.exp c : ℂ)*z) (fun _ => -p.b*c) y.rep := by
    dsimp [G,scaledRepresentative,c]
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rfl
  have hrep : shift (D y).rep ((m : ℝ)*p.r) = G := rep_actual_shift hp G
  have hread : Tendsto (fun n => selectedBankRead p n (⟨e',he'⟩,(D y).rep)) atTop
      (𝓝 ((J (dyadicJoint p x) : ℝ)*p.r)) := by
    apply h1.congr
    intro n
    exact cutBankRead_zero he' hN' (D y).rep n
  have hshift := selectedBankRead_shift hp e' he' (D y).rep ((m : ℝ)*p.r)
  rw [hrep] at hshift
  have hcut := cutBankRead_viewedAt hp he c y.rep
  rw [← hscale] at hcut
  have hl := (hread.add_const ((m : ℝ)*p.r)).add_const ((fracTurn (e.U c)-e.U c)*(p.r/fullTurn))
  have ht := hl.congr' (show ∀ᶠ n in atTop,
    selectedBankRead p n (⟨e',he'⟩,(D y).rep)+(m : ℝ)*p.r+(fracTurn (e.U c)-e.U c)*(p.r/fullTurn) =
      cutBankRead p e c y.rep n from by
    filter_upwards [hshift,hcut] with n hs hc
    rw [← hs,← hc])
  simpa only [add_mul,D,e,c,m,y] using ht

/-- The actual bank calibration at zero and the dyadic cut satisfies the
integer transport relation on entrance pairs. -/
theorem ae_selected_index_transport {p : Seed} (hp : p.good)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) (J : PlanePair p → ℤ)
    (hlim : ∀ᵐ x ∂entrance p, Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r))) :
    ∀ᵐ x ∂entrance p,
      fracTurn (x.1.U (Real.log 2))+(J (dyadicJoint p x) : ℝ)*fullTurn-
        (x.1.U (Real.log 2)+(J x : ℝ)*fullTurn) = -(scaledOffset p x.2 : ℝ)*fullTurn := by
  have h := ae_cut_bank_limits_equal hp (dyadic_pair_bank_limits hp hInv J hlim)
  have hTurn : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hr := (N21_2.seed_r_pos hp).ne'
  filter_upwards [h] with x hx
  field_simp [hTurn,hr] at hx
  linear_combination -hx

end IGBlueprint.Lib.N28_3
