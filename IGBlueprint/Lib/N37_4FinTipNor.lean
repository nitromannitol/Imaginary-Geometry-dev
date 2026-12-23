import IGBlueprint.Lib.N37_4FinTipMes
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N37_4FinTipPas
import IGBlueprint.Lib.N37_4FinTipGeo

/-!
# Node 37.4: the field given the ray up to a free tip

`Fib p U C a J`: what is used of the conditional law `J` of the second ray and the field given the first ray `a`: good rays, codes, the
kernels at rational times and the continuity of the Green form. `nor_tip`: for each stop `S`, on the event of a stop at a free tip, the
field is conditionally normal given the record up to the stop, with the variance of the window off both rays. The exceptional sets do not
depend on `S` in the first four facts, so that `S` may be chosen after `a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive encR decR)

/-- **A function on an event, determined by a record.** -/
theorem factor_on {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace X] [StandardBorelSpace Z]
    [Nonempty Z] {J : Measure Ω} [IsFiniteMeasure J] (hJ : StdAe J) {F : Ω → X} {H : Ω → Z} (hF : AEMeasurable F J) (hH : AEMeasurable H J)
    {c N : Set Ω} (hc : NullMeasurableSet c J) (hN : ∀ᵐ y ∂J, y ∈ N)
    (h : ∀ y ∈ N, ∀ y' ∈ N, F y = F y' → y ∈ c → y' ∈ c ∧ H y' = H y) :
    Known J (observed F) c ∧ ∃ f : X → Z, Measurable f ∧ ∀ᵐ y ∂J, y ∈ c → H y = f (F y) := by
  obtain ⟨c', hc', he⟩ := hc
  have hz : Nonempty Z := inferInstance
  let z₀ : Z := Classical.choice hz
  let G : Ω → Bool × Z := fun y => if y ∈ c then (true, H y) else (false, z₀)
  have hG : AEMeasurable G J := by
    refine ⟨fun y => if y ∈ c' then (true, hH.mk H y) else (false, z₀), Measurable.ite hc' (measurable_const.prodMk hH.measurable_mk) measurable_const, ?_⟩
    filter_upwards [he, hH.ae_eq_mk] with y h1 h2
    have h1 : y ∈ c ↔ y ∈ c' := Iff.of_eq h1
    show (if y ∈ c then _ else _) = if y ∈ c' then _ else _
    by_cases hy : y ∈ c
    · rw [ite_eq_left hy, ite_eq_left (h1.1 hy), h2]
    · rw [ite_eq_right hy, ite_eq_right (mt h1.2 hy)]
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor hJ hF hG (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl) hN (by
    intro x hx y hy hxy
    show (if x ∈ c then _ else _) = if y ∈ c then _ else _
    by_cases h1 : x ∈ c
    · obtain ⟨h2, h3⟩ := h x hx y hy hxy h1
      rw [ite_eq_left h1, ite_eq_left h2, h3]
    · have h2 : y ∉ c := fun h2 => h1 (h y hy x hx hxy.symm h2).1
      rw [ite_eq_right h1, ite_eq_right h2])
  refine ⟨known_iff.2 ⟨(fun r => (g r).1) ⁻¹' {true}, (measurable_fst.comp hg) (measurableSet_singleton _), ?_⟩, fun r => (g r).2,
    measurable_snd.comp hg, ?_⟩
  · filter_upwards [hge] with y hy
    rw [mem_preimage, ← hy, mem_singleton_iff]
    show _ ↔ (if y ∈ c then (true, H y) else (false, z₀)).1 = true
    by_cases h1 : y ∈ c
    · rw [ite_eq_left h1]; exact ⟨fun _ => rfl, fun _ => h1⟩
    · rw [ite_eq_right h1]; exact ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 (by simp)⟩
  · filter_upwards [hge] with y hy h1
    rw [← hy]
    show _ = (if y ∈ c then (true, H y) else (false, z₀)).2
    rw [ite_eq_left h1]

variable {p : Seed} {U C : Window} {a : Ray} {S : PrefixStop} {J : Measure (MaxPair U)}

/-- **The facts on the conditional law given the first ray.** -/
structure Fib (p : Seed) (U : Window) (a : Ray) (J : Measure (MaxPair U)) : Prop where
  adm : LQGMetric.ZBAdmissible U
  prob : IsProbabilityMeasure J
  std : StdAe J
  good : ∀ᵐ y ∂J, TGd U y.1
  ker : ∀ (l : ℕ) (t : ℚ), KerT U a J l t
  cov : ∀ᵐ y ∂J, CovT U a y.1
  rg : ∀ᵐ y ∂J, N25_1Fin.Rg p U y.1
  psv : ∀ᵐ y ∂J, Psv U y.1
  idx : ∃ f, ∀ᵐ y ∂J, IdxR U a y.1 f
  opn : IsOpen (points U \ Ray.rangeAt U 0 a)
  org : (0 : ℂ) ∈ Ray.rangeAt U 0 a

/-- **The facts hold for almost every first ray.** -/
theorem ae_fib' {θ : Fin 2 → ℝ} {m : ℂ → ℝ} {Q : Measure (Spc U)} {K : Ray → Measure (MaxPair U)} (hd : (can U p θ).valid Q m)
    (hK : Given Q Prod.fst Prod.snd K) : ∀ᵐ z ∂Q, Fib p U z.1 (K z.1) := by
  have hQ := isProb hd
  have h1 := ae_both (can U p θ) m Q hd
  have h2 := fibre_can hK (R := fun z => N25_1Fin.Rg p U z.2.1 ∧ Fine U z.2.1) (h1.mono fun z hz => hz.2)
  obtain ⟨f, hf⟩ := ae_idx hd
  filter_upwards [ae_gau hd hK, fibre_std hK hd, h2, kernel_times hd hK, cov_fib hd hK, fibre_can hK (R := fun z => Psv U z.2.1) (ae_pas_can hd),
    fibre_can hK (R := fun z => IdxR U z.1 z.2.1 (f z.1)) hf, ae_rays (can U p θ) m Q hd, (N37_2Fin.ae_rg hd).2] with z k1 k2 k3 k4 k5 k6 k7 k8 k9
  exact ⟨hd.2.2.1.1.2, k1.1, k2, k3.mono fun y hy => ⟨hy.2, fun n => (hy.1.adm n).good⟩, k4, k5, k3.mono fun y hy => hy.1, k6, ⟨_, k7⟩,
    k8.open_off, zero_mem_range (k9 0)⟩

namespace Fib

variable (h : Fib p U a J)
include h

theorem aem_rec (l : ℕ) (t : ℝ) : AEMeasurable (Rc U l t) J := by
  have h1 : AEMeasurable (fun y : MaxPair U => Tl U l t y.1) J := by
    refine aemeasurable_const.min ?_
    refine ((Cod.measurable_tm (U := U) l).comp measurable_wOf).aemeasurable.congr (h.good.mono fun y hy => ?_)
    exact (Cod.end_eq (wOf_eq hy) l).symm
  exact h1.prodMk (aem_sample h.good h1)

theorem rec_mono (l : ℕ) {s t : ℝ} (hst : s ≤ t) :
    ∃ f : ℝ × N28_2Fin.RayStd → ℝ × N28_2Fin.RayStd, Measurable f ∧ ∀ᵐ y ∂J, f (Rc U l t y) = Rc U l s y := by
  have := h.prob
  obtain ⟨f, hf, hfe⟩ := N26_1Fin.inj_factor h.std (h.aem_rec l t) (h.aem_rec l s) (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) (E := {y | TGd U y.1}) h.good (by
      intro y hy y' hy' he
      have e1 : Tl U l t y.1 = Tl U l t y'.1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      change encR ((RayCut.cut (Tl U l t y.1)).sample y.1) = encR ((RayCut.cut (Tl U l t y'.1)).sample y'.1) at e2
      rw [← e1] at e2
      have hs := TGd.code hy hy' e2
      have e3 : ∀ q : Ray, Tl U l s q = min s (Tl U l t q) := fun q => by unfold Tl; rw [← min_assoc, min_eq_left hst]
      show (Tl U l s y.1, _) = (Tl U l s y'.1, _)
      rw [e3, e3, ← e1, sample_mono hs (min_le_right _ _)])
  exact ⟨f, hf, hfe.mono fun y hy => hy.symm⟩

theorem null_evl (hS : S.Valid) (l : ℕ) : NullMeasurableSet {y : MaxPair U | Evl U C S l y.1} J := by
  have h1 : AEMeasurable (fun y : MaxPair U => Ray.endTime U y.1 l) J :=
    ((Cod.measurable_tm (U := U) l).comp measurable_wOf).aemeasurable.congr (h.good.mono fun y hy => (Cod.end_eq (wOf_eq hy) l).symm)
  exact (null_ev h.good hS).inter (nullMeasurableSet_lt (aem_tt h.good hS) h1)

/-- The variance at a time is read from the record. -/
theorem var_read (l : ℕ) (t : ℚ) (φ : Test U) : ∃ g : MaxPair U → ℝ, Measurable[readSigma J (Rc U l t)] g ∧
    (fun y : MaxPair U => greenCov (points (Wn U a y.1 (Tl U l t y.1))) φ φ) =ᵐ[J] g := by
  have := h.prob
  have : Nonempty (Fld U) := ⟨0⟩
  obtain ⟨κ, hκ, hG⟩ := h.ker l t
  obtain ⟨κ', hκ', hκe, -⟩ := N1_1.map_pair_eq_compProd hκ
  let c : ℝ × N28_2Fin.RayStd → ℝ := fun r => -2 * Real.log ‖∫ T : Fld U, cis (T φ) ∂κ' r‖
  have hc : Measurable c := by
    have h1 : Measurable fun T : Fld U => cis (T φ) := N30_5Fin.continuous_cisR.measurable.comp (LQGMetric.measurable_distOn_apply φ)
    exact ((h1.stronglyMeasurable.integral_kernel (κ := κ')).norm.measurable.log).const_mul _
  refine ⟨fun y => c (hκ.1.mk _ y), N30_2Fin.meas_mk hκ.1 hc, ?_⟩
  filter_upwards [hκ.1.ae_eq_mk, ae_of_ae_map hκ.1 hκe, hG] with y h1 h2 ⟨_, M, _, hM⟩
  have h3 : ∫ T : Fld U, cis (T φ) ∂κ (Rc U l t y) = charGaussian (M φ) (greenCov (points (Wn U a y.1 (Tl U l t y.1))) φ φ) := hM φ
  show _ = -2 * Real.log ‖∫ T : Fld U, cis (T φ) ∂κ' (hκ.1.mk _ y)‖
  rw [← h1, h2, h3, N21_2Fin.norm_charGaussian, Real.log_exp]; ring

/-- **The records at rational times around the stop.** -/
theorem atTime (hS : S.Valid) (l : ℕ) : ∃ (E : Set (MaxPair U)) (T : MaxPair U → ℝ), (∀ᵐ y ∂J, y ∈ E ↔ Evl U C S l y.1) ∧
    (∀ᵐ y ∂J, T y = Tt U C S y.1) ∧ AtTime J (fun t : ℚ => Rc U l t) E T (Ft U C S) := by
  have := h.prob
  obtain ⟨E, hE, hEe⟩ := h.null_evl (C := C) hS l
  have hT := aem_tt (C := C) h.good hS
  have hE' : ∀ᵐ y ∂J, y ∈ E ↔ Evl U C S l y.1 := hEe.mono fun y hy => (Iff.of_eq hy).symm
  have hT' : ∀ᵐ y ∂J, hT.mk _ y = Tt U C S y.1 := hT.ae_eq_mk.mono fun y hy => hy.symm
  set T := hT.mk _ with hTd
  have hcell : ∀ s t : ℚ, MeasurableSet (cell E T s t) := fun s t =>
    hE.inter ((measurableSet_le measurable_const hT.measurable_mk).inter (measurableSet_lt hT.measurable_mk measurable_const))
  have hF := aem_ft (C := C) h.good hS
  have hN : ∀ᵐ y ∂J, y ∈ {y : MaxPair U | TGd U y.1 ∧ (y ∈ E ↔ Evl U C S l y.1) ∧ T y = Tt U C S y.1} := by
    filter_upwards [h.good, hE', hT'] with y h1 h2 h3 using ⟨h1, h2, h3⟩
  refine ⟨E, T, hE', hT', hE, hT.measurable_mk, fun s t hst => ?_, fun s t hst => ?_⟩
  · refine factor_on h.std (h.aem_rec l t) hF (hcell s t).nullMeasurableSet hN ?_
    rintro y ⟨g1, g2, g3⟩ y' ⟨g1', g2', g3'⟩ he ⟨h1, h2, h3⟩
    rw [g3] at h2 h3
    obtain ⟨k1, k2, k3⟩ := up_inj hS g1 g1' he (g2.1 h1) h3
    exact ⟨⟨g2'.2 k1, by rw [g3', k2]; exact h2, by rw [g3', k2]; exact h3⟩, k3⟩
  · refine factor_on h.std hF (h.aem_rec l s) (hcell s t).nullMeasurableSet hN ?_
    rintro y ⟨g1, g2, g3⟩ y' ⟨g1', g2', g3'⟩ he ⟨h1, h2, h3⟩
    rw [g3] at h2 h3
    obtain ⟨k1, k2, k3⟩ := dn_inj hS g1 g1' he (g2.1 h1)
    exact ⟨⟨g2'.2 k1, by rw [g3', k2]; exact h2, by rw [g3', k2]; exact h3⟩, k3 s h2⟩

/-- **The field given the record up to a free tip.** -/
theorem nor_tip (hS : S.Valid) (φ : Test U) : N30_5Fin.Nor J (readSigma J (Ft U C S)) {y | Ev U C S y.1} (fun y => y.2 φ)
    fun y => greenCov (points (Wn U a y.1 (Tt U C S y.1))) φ φ := by
  have := h.prob
  have hY : AEMeasurable (fun y : MaxPair U => y.2 φ) J := ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).aemeasurable
  choose E T hE hT hA using fun l => h.atTime (C := C) hS l
  have key : ∀ l, N30_5Fin.Nor J (readSigma J (Ft U C S)) (E l) (fun y => y.2 φ)
      fun y => greenCov (points (Wn U a y.1 (Tl U l (T l y) y.1))) φ φ := fun l => by
    refine nor_at (v := fun t y => greenCov (points (Wn U a y.1 (Tl U l t y.1))) φ φ) (Λ := greenCov (points U) φ φ) (hA l) hY
      (fun s t hst => h.rec_mono l (Rat.cast_le.2 hst)) (fun t => h.var_read l t φ) (fun t => ?_) ?_
    · obtain ⟨κ, hκ, hG⟩ := h.ker l t
      exact nor_of_given h.adm hκ (hG.mono fun y hy => ⟨Wn_le, hy.2.imp fun M hM => hM.2⟩) φ
    · filter_upwards [h.cov] with y hy
      obtain ⟨h1, h2⟩ := hy φ l
      exact ⟨h1, fun t t' ht => (h2 t t' ht).2, fun t => N30_5FinMkCov.green_mono h.adm Wn_le φ⟩
  refine N30_5FinMk.nor_glue (A := E) (fun l => ?_) (fun l => N30_5FinMk.nor_mono (key l) ?_) ?_
  · -- the level is read from the record
    have hN : ∀ᵐ y ∂J, y ∈ {y : MaxPair U | TGd U y.1 ∧ (y ∈ E l ↔ Evl U C S l y.1)} := by
      filter_upwards [h.good, hE l] with y h1 h2 using ⟨h1, h2⟩
    have h1 := (factor_on h.std (aem_ft (C := C) h.good hS) (H := fun _ => true) aemeasurable_const (hA l).setE.nullMeasurableSet hN (by
      rintro y ⟨g1, g2⟩ y' ⟨g1', g2'⟩ he hy
      exact ⟨g2'.2 (dn_inj hS g1 g1' he (g2.1 hy)).1, rfl⟩)).1
    exact mem_readSigma.2 ⟨(hA l).setE, known_iff.1 h1⟩
  · filter_upwards [hE l, hT l] with y h1 h2 ⟨h3, _⟩
    refine ⟨h3, ?_⟩
    have h4 := (h1.1 h3).2
    rw [h2, show Tl U l (Tt U C S y.1) y.1 = Tt U C S y.1 from min_eq_left h4.le]
  · filter_upwards [ae_all_iff.2 hE, h.good] with y h1 h2 h3
    obtain ⟨n, hn⟩ := h2.fine.walks.level (Tt_hit h2.fine hS h3).1.1
    exact ⟨n, (h1 n).2 ⟨h3, hn⟩⟩

end Fib

end IGBlueprint.Lib.N37_4Fin
