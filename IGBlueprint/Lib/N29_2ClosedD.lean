import IGBlueprint.Lib.N29_2ClosedC
import IGBlueprint.Lib.N29_1BankEquality
import IGBlueprint.Lib.N29_2RelativeCovariance

/-!
# Nodes 29.1 and 29.2 from 27.5 and 28.2: the bank limits

The declarations of the named modules, word for word, with the proved versions of 21.2, 21.3, 22.1,
23.1, 24.1, 24.4 and 28.3 (`N24_5Closed`, `N28_4FinRkA` to `RkE`) in place of the frozen ones, and
with the exact frozen 27.5 and 28.2 as hypotheses where they are used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_2Closed

/-! From `N29_1CanonicalBank`. -/

section

open IGBlueprint.Lib.N29_1
open Set Filter Topology MeasureTheory
open IGBlueprint N29_2

/-- A single sampled alignment identifies the bank limit almost surely on the
canonical field law, without an assertion about alignments of exceptional fields. -/
theorem ae_canonicalBank_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Seed} {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} (hp : p.good)
    (hs : RaySample (.plane p.r) p P 0 θ h γ) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e)
    (J : WPField p.r → ℤ) (hJ : Measurable J) (L : WPField p.r → ℝ → ℂ)
    (hshape : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → L y = deck (J y) ∘ (F y).tipLog)
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (B : ℕ → PlaneRay × PlaneField → ℝ) (hB : ∀ n, Measurable (B n))
    (hBe : ∀ n e (he : e.generated) H, B n (e,H) = selectedBankRead p n (⟨e,he⟩,H)) :
    ∀ᵐ y ∂wpField p.r, Tendsto (fun n => B n (F y,y.rep)) atTop (𝓝 ((J y : ℝ)*p.r)) := by
  let H := fun ω => moveField ⊤ 0 (θ*p.σ) (h ω)
  let Y := fun ω => reduceField p.r (H ω)
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp hs
  have hregY : ∀ᵐ ω ∂P, (F (Y ω)).generated ∧ LogProps (F (Y ω)) := by
    refine ae_of_ae_map hY.1 (p := fun y => (F y).generated ∧ LogProps (F y)) ?_
    rw [hY.2]
    exact ae_planeVersion_of_property hp hF hreg
  let C := fun n (y : WPField p.r) => B n (F y,y.rep) - (J y : ℝ)*p.r
  have hC (n : ℕ) : Measurable (C n) :=
    ((hB n).comp (hF.1.prodMk (N21_2.measurable_rep (N21_2.seed_r_pos hp)))).sub
      (((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp hJ).mul_const _)
  have hA : MeasurableSet {y | Tendsto (fun n => C n y) atTop (𝓝 0)} := measurableSet_tendsto _ hC
  have hAE : ∀ᵐ ω ∂P, Tendsto (fun n => C n (Y ω)) atTop (𝓝 0) := by
    filter_upwards [hregY,ae_sample_from_planeVersion hs hF] with ω hreg' ha
    obtain ⟨i,hi,_⟩ := ha
    let y := Y ω
    let e := F y
    let m := ⌊H ω (unitTest ⊤)/p.r⌋
    have he : e.generated := hreg'.1
    have hn : ∀ t, e.η t ≠ 0 := hreg'.2.ne
    have hr := hread (H ω) he hn i hi
    change deck i ∘ e.tipLog = deck m ∘ L y at hr
    rw [hshape y he hn] at hr
    have hh := congrArg Complex.im (congrFun hr 0)
    have hturn : 0 < fullTurn := by unfold fullTurn; positivity
    have hij : i = m+J y := by
      simp only [Function.comp_apply,deck,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,add_zero,zero_add] at hh
      have h' : (i : ℝ)*fullTurn = ((m : ℝ)+(J y : ℝ))*fullTurn := by nlinarith only [hh]
      exact_mod_cast mul_right_cancel₀ hturn.ne' h'
    have hrep : y.rep = shift (H ω) (((-m : ℤ) : ℝ)*p.r) := N21_2.rep_reduce (N21_2.seed_r_pos hp) _
    have hal := aligned_add_int (N24_5Ray.atTip_of_generated he 0).1 hi (-m)
    rw [← hrep,show i + -m = J y by omega] at hal
    have hl := selectedBankRead_limit_of_aligned hp (⟨e,he⟩,y.rep) (J y) hal
    have hc := hl.sub_const ((J y : ℝ)*p.r)
    change Tendsto (fun n => B n (e,y.rep)-(J y : ℝ)*p.r) atTop (𝓝 0)
    simp_rw [hBe _ e he y.rep]
    simpa only [sub_self] using hc
  have hAE' : ∀ᵐ y ∂wpField p.r, Tendsto (fun n => C n y) atTop (𝓝 0) := by
    rw [← hY.2]
    exact (ae_map_iff hY.1 hA).2 hAE
  filter_upwards [hAE'] with y hy
  have hh := hy.add tendsto_const_nhds (b := (J y : ℝ)*p.r)
  simpa only [C,sub_add_cancel,zero_add] using hh

end


/-! From `N29_1DyadicBank`. -/

section

open IGBlueprint.Lib.N29_1
open Set Filter Topology MeasureTheory
open IGBlueprint N29_2

/-- The actual late bank limit is read using the same normalized canonical
section as the initial one, with the precise dilation and driver-turn offsets. -/
theorem dyadic_bank_limits {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ (F y).normalized)
    (J : WPField p.r → ℤ) (B : ℕ → PlaneRay × PlaneField → ℝ)
    (hBe : ∀ n e (he : e.generated) H, B n (e,H) = selectedBankRead p n (⟨e,he⟩,H))
    (hlim : ∀ᵐ y ∂wpField p.r, Tendsto (fun n => B n (F y,y.rep)) atTop (𝓝 ((J y : ℝ)*p.r))) :
    ∀ᵐ y ∂wpField p.r,
      Tendsto (fun n => cutBankRead p (F y) 0 y.rep n) atTop (𝓝 ((J y : ℝ)*p.r)) ∧
      Tendsto (fun n => cutBankRead p (F y) (Real.log 2) y.rep n) atTop
        (𝓝 (((J (dyadicField p y) : ℝ)+(scaledOffset p y : ℝ))*p.r +
          (fracTurn ((F y).U (Real.log 2))-(F y).U (Real.log 2))*(p.r/fullTurn))) := by
  let D := dyadicField p
  let c := Real.log 2
  have hDm : Measurable D := N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _
  have hDlaw := wpField_map_dyadic hp hInv
  have hlate : ∀ᵐ y ∂wpField p.r, Tendsto (fun n => B n (F (D y),(D y).rep)) atTop (𝓝 ((J (D y) : ℝ)*p.r)) := by
    refine ae_of_ae_map hDm.aemeasurable (p := fun y => Tendsto (fun n => B n (F y,y.rep)) atTop (𝓝 ((J y : ℝ)*p.r))) ?_
    rwa [hDlaw]
  filter_upwards [hgen,hlim,hlate,ae_planeVersion_dyadic hp hF hInv] with y ⟨he,hN⟩ h0 h1 hdy
  let e := F y
  let e' := e.viewedAt c
  have he' := N24_5Scale.viewedAt_generated c he
  have heq : F (D y) = e' := hdy
  constructor
  · refine h0.congr' (Eventually.of_forall fun n => ?_)
    change B n (e,y.rep) = cutBankRead p e 0 y.rep n
    rw [cutBankRead_zero he hN,hBe n e he y.rep]
  · let G := scaledRepresentative p y
    let m := scaledOffset p y
    have hscale : G = pullAdd ⊤ (fun z : ℂ => (Real.exp c : ℂ)*z) (fun _ => -p.b*c) y.rep := by
      dsimp [G,scaledRepresentative,c]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rfl
    have hrep : shift (D y).rep ((m : ℝ)*p.r) = G := rep_actual_shift hp G
    rw [heq] at h1
    have hread : Tendsto (fun n => selectedBankRead p n (⟨e',he'⟩,(D y).rep)) atTop (𝓝 ((J (D y) : ℝ)*p.r)) :=
      h1.congr' (Eventually.of_forall fun n => hBe n e' he' (D y).rep)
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
    simpa only [add_mul,D,e,c,m] using ht

end


/-! From `N29_1BankEquality`. -/

section

open IGBlueprint.Lib.N29_1
open Set Filter Topology MeasureTheory ProbabilityTheory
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
  obtain ⟨ε,hε,τ,hτ,hInc⟩ := N28_4Fin.Rk.short_bank_increment_inMeasure hp R hRm hRe
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let P := entrance p
  let E := fun m => bankPartitionEvent (p := p) c ε τ m
  let V := fun n (x : PlanePair p) => R c n (x.1,x.2.rep)
  let U := fun n (x : PlanePair p) => R 0 n (x.1,x.2.rep)
  let u := fun x : PlanePair p => (J x.2 : ℝ)*p.r
  let v := fun x : PlanePair p => ((J (dyadicField p x.2) : ℝ)+(scaledOffset p x.2 : ℝ))*p.r+
    (fracTurn ((F x.2).U c)-(F x.2).U c)*(p.r/fullTurn)
  haveI := N24_5.Closed.isProb_entrance hp
  have hE (m : ℕ) : MeasurableSet (E m) := measurableSet_bankPartitionEvent c ε τ m
  have hcanon := (N24_5.Closed.isEntrance hp).2.2.1
  have hcover : ∀ᵐ x ∂P, ∃ m, x ∈ E m := by
    filter_upwards [hcanon] with x hx
    exact exists_bankPartitionEvent hc hε hτ (N24_5.continuous_U_of_generated (fun t => (hx.2 t).1))
  have hends := dyadic_bank_limits hp hF hInv hgen J B hBe hlim
  have hends' : ∀ᵐ x ∂P,
      Tendsto (fun n => cutBankRead p (F x.2) 0 x.2.rep n) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => cutBankRead p (F x.2) c x.2.rep n) atTop (𝓝 (v x)) := by
    exact ae_of_ae_map measurable_snd.aemeasurable (by rw [N24_5.Closed.map_snd_entrance hp]; exact hends)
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

end


/-! From `N29_2RelativeCovariance`. -/

section

open IGBlueprint.Lib.N29_2
open Filter MeasureTheory Set Topology
open IGBlueprint N29_1

/-- Relative equality of the transported raw drivers, including the canonical section
offsets, suffices for the common range covariance of a pair at a fixed angular difference. -/
theorem canonical_covariance_of_relative_driver {p : Seed} (hp : p.good) (d : ℝ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (J : WPField p.r → ℤ) (L : WPField p.r → ℝ → ℂ)
    (hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ ∀ t, (F y).η t ≠ 0)
    (hline : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → L y = deck (J y) ∘ (F y).tipLog)
    (hdiff : ∀ᵐ y ∂wpField p.r,
      let e := F y
      let f := F (y.raise d)
      let c := Real.log 2
      let j := J (y.raise d) + angleOffset p d y
      let j' := J ((dyadicField p y).raise d) + angleOffset p d (dyadicField p y)
      fracTurn (e.U c) + (J (dyadicField p y) : ℝ) * fullTurn - (e.U c + (J y : ℝ) * fullTurn) =
      fracTurn (f.U c) + (j' : ℝ) * fullTurn - (f.U c + (j : ℝ) * fullTurn)) :
    ∀ᵐ y ∂wpField p.r, ∃ w : ℂ,
      range (L (dyadicField p y)) = (fun z => z + w) '' range (L y) ∧
      range (deck (angleOffset p d (dyadicField p y)) ∘ L ((dyadicField p y).raise d)) =
        (fun z => z + w) '' range (deck (angleOffset p d y) ∘ L (y.raise d)) := by
  let D := dyadicField p
  let R := fun y : WPField p.r => y.raise d
  have hDm : Measurable D := N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _
  have hRm : Measurable R := measurable_modField_raise (N21_2.seed_r_pos hp) d
  have hDlaw : (wpField p.r).map D = wpField p.r := wpField_map_dyadic hp hInv
  have hRlaw : (wpField p.r).map R = wpField p.r := wpField_map_raise hp d
  have hDY := ae_planeVersion_dyadic hp hF hInv
  have hDYR : ∀ᵐ y ∂wpField p.r, F (D (R y)) = dyadicRay (F (R y)) := by
    refine ae_of_ae_map hRm.aemeasurable (p := fun y => F (D y) = dyadicRay (F y)) ?_
    rwa [hRlaw]
  have hDgen : ∀ᵐ y ∂wpField p.r, (F (D y)).generated ∧ ∀ t, (F (D y)).η t ≠ 0 := by
    refine ae_of_ae_map hDm.aemeasurable (p := fun y => (F y).generated ∧ ∀ t, (F y).η t ≠ 0) ?_
    rwa [hDlaw]
  have hRgen : ∀ᵐ y ∂wpField p.r, (F (R y)).generated ∧ ∀ t, (F (R y)).η t ≠ 0 := by
    refine ae_of_ae_map hRm.aemeasurable (p := fun y => (F y).generated ∧ ∀ t, (F y).η t ≠ 0) ?_
    rwa [hRlaw]
  have hRDgen : ∀ᵐ y ∂wpField p.r, (F (R (D y))).generated ∧ ∀ t, (F (R (D y))).η t ≠ 0 := by
    refine ae_of_ae_map hDm.aemeasurable (p := fun y => (F (R y)).generated ∧ ∀ t, (F (R y)).η t ≠ 0) ?_
    rwa [hDlaw]
  filter_upwards [hgen, hDgen, hRgen, hRDgen, hDY, hDYR, hdiff] with y he heD hf hfD hDy hDr hd
  have hFro : F (R (D y)) = dyadicRay (F (R y)) := by
    have hcomm : D (R y) = R (D y) := dyadicField_raise hp d y
    rw [← hcomm]
    exact hDr
  have hl0 := hline y he.1 he.2
  have hl1 := hline (R y) hf.1 hf.2
  have hld0 := hline (D y) heD.1 heD.2
  have hld1 := hline (R (D y)) hfD.1 hfD.2
  let j := J (R y) + angleOffset p d y
  let j' := J (R (D y)) + angleOffset p d (D y)
  have h := common_selected_range_transport he.1 hf.1 (Real.log 2) (J y) j (J (D y)) j' hd
  have hcomp (a b : ℤ) (f : ℝ → ℂ) : deck b ∘ (deck a ∘ f) = deck (a+b) ∘ f := by
    funext t
    exact deck_deck a b _
  change ∃ w : ℂ,
    range (L (D y)) = (fun z => z + w) '' range (L y) ∧
    range (deck (angleOffset p d (D y)) ∘ L (R (D y))) =
      (fun z => z + w) '' range (deck (angleOffset p d y) ∘ L (R y))
  rw [hl0, hl1, hld0, hld1, hcomp, hcomp]
  change F (D y) = dyadicRay (F y) at hDy
  rw [hDy, hFro]
  exact h

end

end IGBlueprint.Lib.N29_2Closed
