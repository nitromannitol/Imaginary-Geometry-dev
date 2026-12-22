import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.RawPrefixMatch
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N9_3_RemoveZero

/-! A simple prefix of a regular line gives an increasing clock that the chart follows, node 27.3. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

variable {k : ℝ}

/-- Two simple raw curves with matching cost zero differ by an increasing change of clock. -/
theorem exists_mono_clock {P Q : RawCurve} (hm : matchCost P Q = 0)
    (hP : Function.Injective P) (hQ : Function.Injective Q) :
    ∃ e : unitInterval → unitInterval, Continuous e ∧ StrictMono e ∧ e 0 = 0 ∧
      ∀ s, Q (e s) = P s := by
  have hm' : matchCost Q P = 0 := by rw [CurveBorel.matchCost_comm]; exact hm
  choose e he himg using fun s => N24_5.exists_match hm s
  have hmono : StrictMono e := by
    intro s s' hss
    have hsub : Q '' Iic (e s) ⊆ Q '' Iic (e s') := by
      rw [← himg s, ← himg s']
      exact image_mono (Iic_subset_Iic.2 hss.le)
    have hle : e s ≤ e s' := hQ.mem_set_image.1 (hsub ⟨e s, self_mem_Iic, rfl⟩)
    refine lt_of_le_of_ne hle fun h => hss.ne (hP ?_)
    rw [← he s, ← he s', h]
  have hsurj : Function.Surjective e := by
    intro v
    obtain ⟨s, hs, -⟩ := N24_5.exists_match hm' v
    exact ⟨s, hQ ((he s).trans hs)⟩
  refine ⟨e, (hmono.orderIsoOfSurjective e hsurj).continuous, hmono, ?_, he⟩
  obtain ⟨s, hs⟩ := hsurj 0
  refine le_antisymm ((hmono.monotone (show (0 : unitInterval) ≤ s from s.2.1)).trans_eq hs) ?_
  exact (e 0).2.1

theorem followPrefix {x θ u r : ℝ} {C : GateChart} {a : Passage}
    {p : ℝ → ℂ} {c : Curve} (ht : Track k x θ C a u r p)
    (hm : points C.cap ⊆ H) (hg : RegularLine x c)
    (hp : (initialArc p u r).Prefix c) :
    ∃ j, Clock p u r (boundaryPassage k θ c) j ∧
      Follows C k a (boundaryPassage k θ c) u r j := by
  obtain ⟨hur, hpc, hpi, hpu, hsub, hmem, hmap, L, hL, hLu, hgerm⟩ := ht
  obtain ⟨hsimp, hstart, hcl, hfin⟩ := hg
  obtain ⟨t0, ht0, heq⟩ := hp
  have hru : 0 < r - u := sub_pos.2 hur
  set F1 : ℝ → Sph := fun s => c.run (t0 * s) with hF1
  set F2 : ℝ → Sph := fun v => pt (p (u + (r - u) * v)) with hF2
  have haff : ∀ s ∈ unitInterval, u + (r - u) * s ∈ Icc u r := fun s hs => by
    have h1 := mul_le_mul_of_nonneg_left hs.2 hru.le
    have h2 := mul_nonneg hru.le hs.1
    exact ⟨by linarith, by linarith⟩
  have hF1c : ContinuousOn F1 unitInterval :=
    ((N17_2Window.continuous_run c).comp (continuous_const.mul continuous_id)).continuousOn
  have hF2c : ContinuousOn F2 unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (hpc.comp (by fun_prop : Continuous fun v : ℝ => u + (r - u) * v).continuousOn haff)
  have heq' : Curve.ofFun F1 = Curve.ofFun F2 := by
    have h1 : c.part 0 t0 = Curve.ofFun F1 := by
      unfold Curve.part
      congr 1
      funext s
      simp [hF1]
    rw [← h1]
    exact heq
  obtain ⟨R1, hR1, e1⟩ : ∃ R : RawCurve, (∀ s : unitInterval, R s = F1 s) ∧
      Curve.ofFun F1 = Curve.ofRaw R :=
    ⟨_, fun s => N1_2.ofFun_spec hF1c s, rfl⟩
  obtain ⟨R2, hR2, e2⟩ : ∃ R : RawCurve, (∀ s : unitInterval, R s = F2 s) ∧
      Curve.ofFun F2 = Curve.ofRaw R :=
    ⟨_, fun s => N1_2.ofFun_spec hF2c s, rfl⟩
  have hm21 : matchCost R2 R1 = 0 :=
    matchCost_eq_zero_of_ofRaw_eq (e2.symm.trans (heq'.symm.trans e1))
  have hR2i : Function.Injective R2 := by
    intro s s' h
    rw [hR2, hR2] at h
    have h1 := hpi (haff s s.2) (haff s' s'.2) (OnePoint.coe_injective h)
    exact Subtype.ext (mul_left_cancel₀ hru.ne' (add_left_cancel h1))
  have ht00 : 0 < t0 := by
    refine lt_of_le_of_ne ht0.1 fun h => ?_
    obtain ⟨v, hv, -⟩ := N24_5.exists_match hm21 0
    obtain ⟨v', hv', -⟩ := N24_5.exists_match hm21 1
    have h1 : R1 v = R1 v' := by
      rw [hR1, hR1]
      simp only [hF1, ← h, zero_mul]
    have h2 := hR2i (hv.symm.trans (h1.trans hv'))
    exact zero_ne_one h2
  have hmemI : ∀ s ∈ unitInterval, t0 * s ∈ unitInterval := fun s hs =>
    ⟨mul_nonneg ht0.1 hs.1, mul_le_one₀ ht0.2 hs.1 hs.2⟩
  have hR1i : Function.Injective R1 := by
    intro s s' h
    rw [hR1, hR1] at h
    exact Subtype.ext (mul_left_cancel₀ ht00.ne' (hsimp (hmemI s s.2) (hmemI s' s'.2) h))
  obtain ⟨e, hec, hemono, he0, he⟩ := exists_mono_clock hm21 hR2i hR1i
  set nrm : ℝ → unitInterval := fun y => projIcc 0 1 zero_le_one ((y - u) / (r - u)) with hnrm
  set j : ℝ → ℝ := fun y => t0 * (e (nrm y) : ℝ) with hj
  have hnv : ∀ y ∈ Icc u r, (nrm y : ℝ) = (y - u) / (r - u) := fun y hy => by
    have h1 : (y - u) / (r - u) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hy.1]) hru.le, by rw [div_le_one hru]; linarith [hy.2]⟩
    simp only [hnrm]
    rw [projIcc_of_mem _ h1]
  have hnlt : ∀ y ∈ Icc u r, ∀ y' ∈ Icc u r, y < y' → nrm y < nrm y' := fun y hy y' hy' h => by
    show (nrm y : ℝ) < nrm y'
    rw [hnv y hy, hnv y' hy']
    exact div_lt_div_of_pos_right (by linarith) hru
  have hju : j u = 0 := by
    have h1 : nrm u = 0 := Subtype.ext (by rw [hnv u ⟨le_rfl, hur.le⟩, sub_self, zero_div]; rfl)
    simp only [hj, h1, he0]
    simp
  have hjm : StrictMonoOn j (Icc u r) := fun y hy y' hy' h =>
    mul_lt_mul_of_pos_left (hemono (hnlt y hy y' hy' h)) ht00
  have hjc : Continuous j := by
    refine continuous_const.mul (continuous_subtype_val.comp (hec.comp ?_))
    exact continuous_projIcc.comp (by fun_prop)
  have hj1 : ∀ y, j y ≤ 1 := fun y =>
    mul_le_one₀ ht0.2 (e (nrm y)).2.1 (e (nrm y)).2.2
  have hj0 : ∀ y ∈ Ioc u r, 0 < j y := fun y hy => by
    have := hjm ⟨le_rfl, hur.le⟩ ⟨hy.1.le, hy.2⟩ hy.1
    rwa [hju] at this
  have hjpos : ∀ y ∈ Icc u r, (boundaryPassage k θ c).pos (j y) = p y := by
    intro y hy
    have h1 : c.run (j y) = pt (p y) := by
      have h2 := he (nrm y)
      rw [hR1, hR2] at h2
      have h3 : u + (r - u) * (nrm y : ℝ) = y := by
        rw [hnv y hy, mul_div_cancel₀ _ hru.ne']; ring
      simp only [hF1, hF2, h3] at h2
      exact h2
    show value (c.run (j y)) = p y
    rw [h1]
    rfl
  refine ⟨j, ⟨hju, hjm, hjc.continuousOn, hjpos⟩, hjm.mono Ioo_subset_Icc_self,
    hjc.continuousOn, fun y hy => ?_⟩
  have h0 : (value (c.run 0)).im = 0 := by
    have h1 : c.run 0 = pt (x : ℂ) := hstart
    rw [h1]
    exact Complex.ofReal_im x
  have him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (value (c.run t)).im := by
    intro t ht
    have h1 : c.run t ∈ closure half := hcl ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have h2 := N74_1Full.pt_value (hfin t (Ioo_subset_Ico_self ht))
    rw [← h2] at h1
    exact N9_3.im_nonneg_of_mem_closure_half h1
  obtain ⟨hlift, hbase, -⟩ := N27_4.boundaryPassage_spec (k := k) (θ := θ) hfin
    (hsimp.mono Ico_subset_Icc_self) h0 him
  have hyI : y ∈ Icc u r := Ioo_subset_Icc_self hy
  have hjr : ∀ z ∈ Ico u r, j z ∈ Ico (0 : ℝ) 1 := fun z hz => by
    have hzI : z ∈ Icc u r := Ico_subset_Icc_self hz
    refine ⟨mul_nonneg ht0.1 (e (nrm z)).2.1, ?_⟩
    exact (hjm hzI ⟨hur.le, le_rfl⟩ hz.2).trans_le (hj1 r)
  have hjy := hjr y (Ioo_subset_Ico_self hy)
  have hjy0 : 0 < j y := hj0 y ⟨hy.1, hy.2.le⟩
  have hpre : ∀ w ∈ Icc 0 (j y), ∃ z ∈ Icc u y, j z = w := fun w hw => by
    have h1 := intermediate_value_Icc hy.1.le hjc.continuousOn
      (show w ∈ Icc (j u) (j y) by rwa [hju])
    exact h1
  have harg : ∀ v ∈ Ioo u r, ∀ w ∈ Ioo u r, v < w →
      (boundaryPassage k θ c).arg (j v) (j w) = L v w := by
    intro v hv w hw hvw
    set S := secantDomain (Ico u r) with hS
    have hSc : IsPreconnected S := by
      have hcv : Convex ℝ S := by
        have h1 : S = (Ico u r ×ˢ Ico u r) ∩ {q : ℝ × ℝ | q.1 - q.2 < 0} := by
          ext q
          simp only [hS, secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg, and_assoc]
        rw [h1]
        refine ((convex_Ico u r).prod (convex_Ico u r)).inter ?_
        exact convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0
      exact hcv.isPreconnected
    have hjlt : ∀ q ∈ S, (j q.1, j q.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
      ⟨hjr _ hq.1, hjr _ hq.2.1,
        hjm (Ico_subset_Icc_self hq.1) (Ico_subset_Icc_self hq.2.1) hq.2.2⟩
    have hsubS : S ⊆ secantDomain (Icc u r) := fun q hq =>
      ⟨Ico_subset_Icc_self hq.1, Ico_subset_Icc_self hq.2.1, hq.2.2⟩
    have hc1 : ContinuousOn (fun q : ℝ × ℝ => (boundaryPassage k θ c).arg (j q.1) (j q.2)) S :=
      hlift.1.comp ((hjc.comp continuous_fst).prodMk (hjc.comp continuous_snd)).continuousOn hjlt
    have hc2 : ContinuousOn (fun q : ℝ × ℝ => L q.1 q.2) S := hL.1.mono hsubS
    have hA1 : ∀ q ∈ S, ArgOf ((boundaryPassage k θ c).arg (j q.1) (j q.2)) (p q.2 - p q.1) := by
      intro q hq
      have h1 := hlift.2 _ (hjlt q hq)
      dsimp only at h1
      rw [hjpos _ (Ico_subset_Icc_self hq.1), hjpos _ (Ico_subset_Icc_self hq.2.1)] at h1
      exact h1
    have hA2 : ∀ q ∈ S, ArgOf (L q.1 q.2) (p q.2 - p q.1) := fun q hq => hL.2 q (hsubS hq)
    have huI : u ∈ Ico u r := ⟨le_rfl, hur⟩
    have hz0 : (u, v) ∈ S := ⟨huI, ⟨hv.1.le, hv.2⟩, hv.1⟩
    have h0eq : (boundaryPassage k θ c).arg (j u) (j v) = L u v := by
      have hjv : j v ∈ Ioo (0 : ℝ) 1 :=
        ⟨hj0 v ⟨hv.1, hv.2.le⟩, (hjr v (Ioo_subset_Ico_self hv)).2⟩
      rw [hju, hbase _ hjv, hLu v ⟨hv.1, hv.2.le⟩, hjpos v (Ioo_subset_Icc_self hv)]
      have h1 : (boundaryPassage k θ c).pos 0 = p u := by
        rw [← hju]; exact hjpos u ⟨le_rfl, hur.le⟩
      rw [h1]
    exact N5_3LiftBase.arg_lifts_eqOn (f := fun q : ℝ × ℝ => p q.2 - p q.1) hSc hc1 hc2 hA1 hA2 hz0 h0eq
      (show (v, w) ∈ S from ⟨⟨hv.1.le, hv.2⟩, ⟨hw.1.le, hw.2⟩, hvw⟩)
  obtain ⟨N, hN, hNg⟩ := hgerm y hy
  set J : Set ℝ := N ∩ Ioo u r with hJ
  have hJn : J ∈ 𝓝 y := inter_mem hN (isOpen_Ioo.mem_nhds hy)
  refine ⟨⟨hjy0, hjy.2, ?_, ?_⟩, J, hJn, fun z hz => hsub (Ioo_subset_Icc_self hz.2), j, rfl,
    ?_, hjm.mono (fun z hz => Ioo_subset_Icc_self hz.2), hjc.continuousOn, ?_, ?_⟩
  · intro w hw w' hw' h
    obtain ⟨z, hz, rfl⟩ := hpre w hw
    obtain ⟨z', hz', rfl⟩ := hpre w' hw'
    have hzI : z ∈ Icc u r := ⟨hz.1, hz.2.trans hy.2.le⟩
    have hzI' : z' ∈ Icc u r := ⟨hz'.1, hz'.2.trans hy.2.le⟩
    rw [hjpos z hzI, hjpos z' hzI'] at h
    rw [hpi hzI hzI' h]
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hpre w (Ioc_subset_Icc_self hw)
    have hzI : z ∈ Icc u r := ⟨hz.1, hz.2.trans hy.2.le⟩
    have hzu : u < z := by
      refine lt_of_le_of_ne hz.1 fun h => ?_
      rw [← h, hju] at hw
      exact lt_irrefl _ hw.1
    rw [hjpos z hzI]
    exact hm (hmem ⟨hzu, hzI.2⟩)
  · intro z hz
    exact ⟨hj0 z ⟨hz.2.1, hz.2.2.le⟩, (hjr z (Ioo_subset_Ico_self hz.2)).2⟩
  · intro z hz
    have hzI : z ∈ Icc u r := Ioo_subset_Icc_self hz.2
    have hzc : z ∈ Ioc u r := ⟨hz.2.1, hz.2.2.le⟩
    rw [hjpos z hzI]
    exact ⟨hmem hzc, hmap z hzc⟩
  · intro v hv w hw hvw
    rw [hjpos v (Ioo_subset_Icc_self hv.2), hjpos w (Ioo_subset_Icc_self hw.2),
      harg v hv.2 w hw.2 hvw, hNg v hv.1 w hw.1 hvw]
    rfl

end IGBlueprint.Lib.N27_3
