import IGBlueprint.Lib.N29_1BankIncrement
import IGBlueprint.Lib.N29_1BankPartition
import IGBlueprint.Lib.N29_1DyadicBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The actual entrance bank readings at zero and at the dyadic cut have the
same limit. The number of short pieces may depend on the observed path. -/
theorem ae_dyadic_bank_equality {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ (F y).normalized)
    (J : WPField p.r → ℤ) (B : ℕ → PlaneRay × PlaneField → ℝ)
    (hBe : ∀ n e (he : e.generated) H, B n (e,H) = selectedBankRead p n (⟨e,he⟩,H))
    (hlim : ∀ᵐ y ∂wpField p.r, Tendsto (fun n => B n (F y,y.rep)) atTop (𝓝 ((J y : ℝ)*p.r))) :
    ∀ᵐ y ∂wpField p.r,
      (J y : ℝ)*p.r = ((J (dyadicField p y) : ℝ)+(scaledOffset p y : ℝ))*p.r +
        (fracTurn ((F y).U (Real.log 2))-(F y).U (Real.log 2))*(p.r/fullTurn) := by
  choose R hRm hRe using fun s n => exists_measurable_cutBankRead p s n
  obtain ⟨ε,hε,τ,hτ,hInc⟩ := short_bank_increment_inMeasure hp R hRm hRe
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let P := entrance p
  let E := fun m => bankPartitionEvent (p := p) c ε τ m
  let V := fun n (x : PlanePair p) => R c n (x.1,x.2.rep)
  let U := fun n (x : PlanePair p) => R 0 n (x.1,x.2.rep)
  let u := fun x : PlanePair p => (J x.2 : ℝ)*p.r
  let v := fun x : PlanePair p => ((J (dyadicField p x.2) : ℝ)+(scaledOffset p x.2 : ℝ))*p.r+
    (fracTurn ((F x.2).U c)-(F x.2).U c)*(p.r/fullTurn)
  haveI := N24_5.isProb_entrance hp
  have hE (m : ℕ) : MeasurableSet (E m) := measurableSet_bankPartitionEvent c ε τ m
  have hcanon := (N24_5.isEntrance hp).2.2.1
  have hcover : ∀ᵐ x ∂P, ∃ m, x ∈ E m := by
    filter_upwards [hcanon] with x hx
    exact exists_bankPartitionEvent hc hε hτ (N24_5.continuous_U_of_generated (fun t => (hx.2 t).1))
  have hends := dyadic_bank_limits hp hF hInv hgen J B hBe hlim
  have hends' : ∀ᵐ x ∂P,
      Tendsto (fun n => cutBankRead p (F x.2) 0 x.2.rep n) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => cutBankRead p (F x.2) c x.2.rep n) atTop (𝓝 (v x)) := by
    exact ae_of_ae_map measurable_snd.aemeasurable (by rw [N24_5.map_snd_entrance hp]; exact hends)
  have hUV : ∀ᵐ x ∂P, Tendsto (fun n => U n x) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => V n x) atTop (𝓝 (v x)) := by
    filter_upwards [hends',hF.2,hcanon] with x hx hrec hcan
    rw [hrec] at hx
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
  change ∀ᵐ x ∂entrance p, u x = v x at hEq
  rw [entrance_eq_map hp hF] at hEq
  exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable hEq

end IGBlueprint.Lib.N29_1
