import IGBlueprint.Lib.N28_4FinRkB
import IGBlueprint.S24Window

/-!
# Node 28.4: the covariant line of an entrance pair, with proved inputs

See `N28_4FinRkA`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N28_4Fin.Rk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

/-! From `N28_3EntranceBank`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory ProbabilityTheory Metric

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- At time zero the actual reciprocal disk representative admits the
integer bank limit supplied by the frozen local opening theorem.
The selected opening is a countable Borel function of the observed record. -/
theorem ae_rechart_bank_integer {p : Seed} (hp : p.good) :
    ∀ᵐ x ∂entrance p, ∃ j : ℤ,
      Tendsto (fun n => capBankRead p (x.1.w 0) (x.1.v 0) (x.1.rechart p 0 x.2).rep n)
        atTop (𝓝 ((j : ℝ)*p.r)) := by
  let P := entrance p
  haveI : IsProbabilityMeasure P := N24_5.Closed.isProb_entrance hp
  let F : PlanePair p → ExteriorRecord := fun x => x.1.record p.ρ 0
  let G : PlanePair p → Radial × ModField punctured p.r := fun x => (x.1.inward 0,x.1.rechart p 0 x.2)
  have hstop : RecordStop p.rayLaw PlaneRay.past (fun _ => 0) := by
    rw [← N24_5.Closed.map_fst_entrance hp]
    exact N21_3.recordStop_const P 0
  obtain ⟨Q,hGiven,hQ⟩ := (IGBlueprint.n24_1.1 p hp) (fun _ => 0) hstop
  change Given P F G Q at hGiven
  change ∀ᵐ z ∂P.map F, ∀ o : Opening, o.a = z.2.2 → o.valid → o.unforced → o.planeGraph p (Q z) at hQ
  have hword : ∀ᵐ z ∂P.map F, z.2.2 ∈ reciprocalRecordSet p.ρ := by
    have hm : MeasurableSet {z : ExteriorRecord | z.2.2 ∈ reciprocalRecordSet p.ρ} :=
      (measurableSet_reciprocalRecordSet p.ρ).preimage (measurable_snd.comp measurable_snd)
    refine (ae_map_iff hGiven.1 hm).2 ?_
    filter_upwards [(N24_5.Closed.isEntrance hp).2.2.1] with x hx
    exact initial_mem_reciprocalRecordSet (fun t => (hx.2 t).1) p.ρ 0
  have hfiber : ∀ᵐ z ∂P.map F, ∀ᵐ y ∂Q z, ∃ j : ℤ,
      Tendsto (fun n => capBankRead p z.2.2.w (RMk.headV z.2.2) y.2.rep n) atTop (𝓝 ((j : ℝ)*p.r)) := by
    filter_upwards [hword,hQ] with z hz hQz
    exact ae_fiber_disk_bank_limit hp hz hQz
  exact N1_1.ae_of_given hGiven (measurableSet_disk_bank_limit p hp) hfiber

/-- The same conditional opening law gives a real integer bank limit in
the actual unreduced exterior field, without assuming field determination
or replacing the entrance ray by a field-measurable version. -/
theorem ae_entrance_bank_integer {p : Seed} (hp : p.good) :
    ∀ᵐ x ∂entrance p, ∃ j : ℤ,
      Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((j : ℝ)*p.r)) := by
  have hV : (points punctured).Nonempty := by
    rw [PlaneTurn.points_punctured]
    refine ⟨(1/2 : ℂ),?_,?_⟩
    · change (1/2 : ℂ) ∈ ball (0 : ℂ) 1
      norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    · norm_num
  filter_upwards [ae_rechart_bank_integer hp,(N24_5.Closed.isEntrance hp).2.2.1] with x hx hc
  obtain ⟨j,hj⟩ := hx
  let e := x.1
  let K := cutExteriorField p e 0 x.2.rep
  let m : ℤ := -⌊K (unitTest punctured)/p.r⌋
  have hrep : (e.rechart p 0 x.2).rep = shift K ((m : ℝ)*p.r) :=
    N25_2Pin.rep_reduce hV (N21_2.seed_r_pos hp) K
  have he : e.generated := fun t => (hc.2 t).1
  have hN : fracTurn (e.U 0) = e.U 0 := hc.1.symm
  have hw : (CircleWord.reciprocal (e.w 0) (e.v 0) p.ρ).legal := by
    have hw0 : e.w 0 = -e.U 0 := by unfold PlaneRay.w; rw [hN]
    have hv0 : e.v 0 = -e.V 0 := by unfold PlaneRay.v PlaneRay.V; rw [hw0]; ring
    have hw' : e.lifted p.ρ 0 = CircleWord.reciprocal (e.w 0) (e.v 0) p.ρ := by rw [hw0,hv0]; rfl
    exact hw' ▸ legal_lifted_of_generated he hp.2 0
  have hs := capBankRead_shift hw K ((m : ℝ)*p.r)
  change Tendsto (fun n => capBankRead p (e.w 0) (e.v 0) (e.rechart p 0 x.2).rep n) atTop
      (𝓝 ((j : ℝ)*p.r)) at hj
  rw [hrep] at hj
  refine ⟨j-m,?_⟩
  have hlim := hj.sub_const ((m : ℝ)*p.r)
  have hreal : (j : ℝ)*p.r-(m : ℝ)*p.r = ((j-m : ℤ) : ℝ)*p.r := by push_cast; ring
  rw [hreal] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs] with n hn
  change capBankRead p (e.w 0) (e.v 0) (shift K ((m : ℝ)*p.r)) n-(m : ℝ)*p.r = cutBankRead p e 0 x.2.rep n
  rw [hn,add_sub_cancel_right]
  change _ = capBankRead p (e.w 0) (e.v 0) K n+(fracTurn (e.U 0)-e.U 0)*(p.r/fullTurn)*capBankMass p (e.w 0) (e.v 0) n
  rw [hN,sub_self,zero_mul,zero_mul,add_zero]

end

/-! From `N28_3SelectedLine`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- The same measurable reader is calibrated on the actual entrance law.
Its logarithmic line is proper and projects to the original tip curve. -/
theorem exists_entrance_selected_line {p : Seed} (hp : p.good) (hk : p.q < 4) :
    ∃ (J : PlanePair p → ℤ) (L : WPField p.r → PlaneRay → ℝ → ℂ), Measurable J ∧
      (∀ t, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 t)) ∧
      (∀ x : PlanePair p, x.1.generated → (∀ t, x.1.η t ≠ 0) →
        L x.2 x.1 = deck (J x) ∘ x.1.tipLog) ∧
      ∀ᵐ x ∂entrance p, x.1.generated ∧ ProperLine (L x.2 x.1) ∧
        (∀ t, Complex.exp (L x.2 x.1 t) = x.1.η t) ∧
        Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r)) := by
  obtain ⟨J,L,hJ,hL,hform,hselect⟩ := exists_selected_line_reader hp
  have hreg : ∀ᵐ x ∂entrance p, LogProps x.1 ∧ Continuous x.1.tipLog := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun e : PlaneRay => LogProps e ∧ Continuous e.tipLog) measurable_fst.aemeasurable ?_
    rw [N24_5.Closed.map_fst_entrance hp]
    exact (ae_logProps hp hk).and (ae_continuous_tipLog hp hk)
  refine ⟨J,L,hJ,hL,hform,?_⟩
  filter_upwards [(N24_5.Closed.isEntrance hp).2.2.1,hreg,ae_entrance_bank_integer hp] with x hcan hreg hbank
  have he : x.1.generated := fun t => (hcan.2 t).1
  obtain ⟨hlog,hcont⟩ := hreg
  have hη : ∀ t, x.1.η t ≠ 0 := hlog.ne
  have hF := hform x he hη
  obtain ⟨j,hj⟩ := hbank
  have hJj := hselect x he j hj
  refine ⟨he,?_,?_,?_⟩
  · rw [hF]
    have hl := properLine_of_isLine (isLine_logLine hlog hcont 0 0 p 0)
    rw [logLine_pos hlog.toTipProps 0 0 ⊤ rfl p 0] at hl
    have hL0 : deck (0+0) ∘ x.1.tipLog = x.1.tipLog := by funext t; simp [deck]
    rw [hL0] at hl
    exact properLine_deck hl _
  · intro t
    rw [hF,Function.comp_apply,exp_deck,exp_tipLog (hlog.tip t) (hlog.ne t)]
  · rw [hJj]
    exact hj

end

/-! From `N28_3RankReader`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory ProbabilityTheory

open IGBlueprint IGBlueprint.Lib.N29_1

/-- Read a conull property of an actual entrance pair in its conditional
ray kernel. The property need not define a globally Borel set. -/
theorem ae_conditional_ray_of_entrance {p : Seed} (hp : p.good)
    {Q : WPField p.r → Measure PlaneRay} (hQ : Given (entrance p) Prod.snd Prod.fst Q)
    {R : WPField p.r → PlaneRay → Prop} (hR : ∀ᵐ z ∂entrance p, R z.2 z.1) :
    ∀ᵐ h ∂wpField p.r, ∀ᵐ e ∂Q h, R h e := by
  haveI := N24_5.Closed.isProb_entrance hp
  obtain ⟨κ,hκ,hκQ,hlaw⟩ := N1_1.map_pair_eq_compProd hQ
  let S : PlaneRay × WPField p.r ≃ᵐ WPField p.r × PlaneRay := MeasurableEquiv.prodComm
  have hR' : ∀ᵐ z ∂(entrance p).map S, R z.1 z.2 :=
    S.measurableEmbedding.ae_map_iff.2 hR
  change ∀ᵐ z ∂(entrance p).map (fun x => (x.2,x.1)), R z.1 z.2 at hR'
  rw [hlaw] at hR'
  have h := Measure.ae_ae_of_ae_compProd hR'
  rw [N24_5.Closed.map_snd_entrance hp] at hκQ h
  filter_upwards [h,hκQ] with y hy he
  rwa [← he]

/-- On the entrance law the selected logarithmic line has an exact dyadic
common translation. The translation depends on the regular field alone,
even when the actual conditional ray given that field is not a point mass. -/
theorem exists_covariant_entrance_line_aligned {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) :
    ∃ L : WPField p.r → PlaneRay → ℝ → ℂ,
      (∀ t, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 t)) ∧
      ∀ᵐ x ∂entrance p, x.1.generated ∧ ProperLine (L x.2 x.1) ∧
        (∀ t, Complex.exp (L x.2 x.1 t) = x.1.η t) ∧
        ProperLine (L (dyadicField p x.2) (dyadicRay x.1)) ∧
        range (L (dyadicField p x.2) (dyadicRay x.1)) =
          (fun z => z+(-(Real.log 2 : ℂ)-((scaledOffset p x.2 : ℤ) : ℂ)*fullTurn*Complex.I)) '' range (L x.2 x.1) ∧
        (∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep → L x.2 x.1 = deck i ∘ x.1.tipLog) := by
  obtain ⟨J,L,hJ,hL,hform,hgood⟩ := exists_entrance_selected_line hp hk
  have hInvGood : ∀ᵐ x ∂entrance p,
      (dyadicRay x.1).generated ∧ ProperLine (L (dyadicField p x.2) (dyadicRay x.1)) ∧
        (∀ t, Complex.exp (L (dyadicField p x.2) (dyadicRay x.1) t) = (dyadicRay x.1).η t) := by
    refine ae_of_ae_map (p := fun x : PlanePair p =>
      x.1.generated ∧ ProperLine (L x.2 x.1) ∧ (∀ t, Complex.exp (L x.2 x.1 t) = x.1.η t)) hInv.1 ?_
    rw [hInv.2]
    exact hgood.mono fun x hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩
  have htrans := ae_selected_index_transport hp hInv J (hgood.mono fun x hx => hx.2.2.2)
  refine ⟨L,hL,?_⟩
  filter_upwards [hgood,hInvGood,htrans,(N24_5.Closed.isEntrance hp).2.2.1] with x hx hy hshift hcan
  obtain ⟨he,hprop,hη,hbank⟩ := hx
  obtain ⟨he',hprop',hη'⟩ := hy
  have hform₁ := hform x he (fun t => hη t ▸ Complex.exp_ne_zero _)
  have hform₂ := hform (dyadicJoint p x) he' (fun t => hη' t ▸ Complex.exp_ne_zero _)
  let c := Real.log 2
  let w := -(c : ℂ)-((scaledOffset p x.2 : ℤ) : ℂ)*fullTurn*Complex.I
  have hpointwise (t : ℝ) : L (dyadicField p x.2) (dyadicRay x.1) t = L x.2 x.1 (t+c)+w := by
    change L (dyadicJoint p x).2 (dyadicJoint p x).1 t = _
    rw [hform₂,hform₁]
    have h := selected_pointwise_viewedAt he c (J x) (J (dyadicJoint p x)) t
    change deck (J (dyadicJoint p x)) ((x.1.viewedAt c).tipLog t) =
      deck (J x) (x.1.tipLog (t+c)) + (-(c : ℂ) +
        ((fracTurn (x.1.U c)+(J (dyadicJoint p x) : ℝ)*fullTurn -
          (x.1.U c+(J x : ℝ)*fullTurn) : ℝ) : ℂ)*Complex.I) at h
    dsimp only [c] at h
    rw [hshift] at h
    change deck (J (dyadicJoint p x)) ((x.1.viewedAt c).tipLog t) =
      deck (J x) (x.1.tipLog (t+c)) + w
    convert h using 2 <;> simp [w,c] <;> ring
  have ha (i : ℤ) (hi : (x.1.addIndex i).aligned p x.2.rep) : L x.2 x.1 = deck i ∘ x.1.tipLog := by
    have hlim := IGBlueprint.Lib.N29_2.selectedBankRead_limit_of_aligned hp (⟨x.1,he⟩,x.2.rep) i hi
    have hlim' : Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((i : ℝ)*p.r)) :=
      hlim.congr fun n => (cutBankRead_zero he hcan.1 x.2.rep n).symm
    have hij := mul_right_cancel₀ (N21_2.seed_r_pos hp).ne' (tendsto_nhds_unique hbank hlim')
    have hji : J x = i := by exact_mod_cast hij
    rwa [hji] at hform₁
  refine ⟨he,hprop,hη,hprop',?_,ha⟩
  change range (L (dyadicField p x.2) (dyadicRay x.1)) = (fun z => z+w) '' range (L x.2 x.1)
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨L x.2 x.1 (t+c),mem_range_self _,(hpointwise t).symm⟩
  · rintro ⟨y,⟨t,rfl⟩,rfl⟩
    refine ⟨t-c,?_⟩
    rw [hpointwise,sub_add_cancel]

end

end IGBlueprint.Lib.N28_4Fin.Rk
