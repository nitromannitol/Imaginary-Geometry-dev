import IGBlueprint.Lib.N42_2_PrefixSplit
import IGBlueprint.Lib.N42_2_PrefixCum
import IGBlueprint.Lib.N42_2_PrefixField
import IGBlueprint.Lib.N42_2_MoveChart
import IGBlueprint.Lib.N42_2_Carry
import IGBlueprint.Lib.N42_2_First
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N15_7Chamber
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N30_2Trace
/-!
# Node 42.2: the old chord, mapped back, is a prefix of the new branch

The two facts of node 35.3 which the move statement uses are a hypothesis: the boundary graphs of a
branching word, and the agreement of two boundary branches until they are split.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped unitInterval Real Classical

namespace IGBlueprint.Lib.N42_2
open IGBlueprint
open IGBlueprint.Lib

/-- The new branch of the move statement. -/
def Q422 (K : ℝ) (w : Word) (e : Sph) (f : SphereMap) (h : HField) :=
  (targetBranch K w e h).map f

private theorem signed_zero422 (K : ℝ) (g : HField) :
    signedIn (dual K) (moveField hWin ((0:ℝ):ℂ) 0 (centeredOut (dual K) g)) = g := by
  rw [signed_move422 (dual K) 0 g]
  have hJ : EqOn (fun z => N7_1F.J (N7_1F.J z + ((0:ℝ):ℂ))) (fun z => z) (points hWin) := by
    intro z _
    simp [N7_1F.J, inv_neg]
  have h0 : EqOn (fun z => -(chi (dual K) * (2 * (N7_1F.J z + ((0:ℝ):ℂ)).arg - π) + 0)
      + chi (dual K) * (π - 2 * z.arg)) (fun _ => (0:ℝ)) (points hWin) := by
    intro z hz
    have hz' : 0 < z.im := hz
    have h1 : z.arg ≠ π := fun h => hz'.ne' (Complex.arg_eq_pi_iff.1 h).2
    have h2 : (N7_1F.J z).arg = π - z.arg := by
      have h3 : z⁻¹.im < 0 := by
        rw [Complex.inv_im]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hz')
          (Complex.normSq_pos.2 fun h => by simp [h] at hz')
      show (-z⁻¹).arg = _
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h3, Complex.arg_inv, if_neg h1]
      ring
    show -(chi (dual K) * (2 * (N7_1F.J z + ((0:ℝ):ℂ)).arg - π) + 0)
      + chi (dual K) * (π - 2 * z.arg) = 0
    rw [Complex.ofReal_zero]
    simp only [add_zero]
    rw [h2]
    ring
  rw [N14_1.pullAdd_congrOn hJ h0 g, N4_6.pullAdd_id le_rfl _ (fun _ => rfl)]
  exact N21_2.restrictField_self g

private theorem ae_field422 {K : ℝ} (hK : 0 < K) {a : Word} (ha : a.ordered) {Q : Curve → Prop}
    (hQ : ∀ᵐ p ∂paired K a, Q p.1) : ∀ᵐ h ∂a.field K, Q (graphPath K a h) := by
  have hG := N15_6.fieldGraph_graphPath hK ha
  have hm : Measurable (fun h => (graphPath K a h, h)) := hG.1.prodMk measurable_id
  have heq : (a.field K).map (fun h => (graphPath K a h, h)) = paired K a := by
    rw [← N4_1.paired_snd' hK ha, Measure.map_map hm measurable_snd]
    refine (Measure.map_congr ?_).trans Measure.map_id
    exact hG.2.mono fun p hp => Prod.ext hp rfl
  rw [← heq] at hQ
  exact ae_of_ae_map hm.aemeasurable hQ

private theorem map_map422 (c : Curve) {g F : Sph → Sph} {C : Set Sph} (hg : Continuous g)
    (hF : ContinuousOn F C) (hm : MapsTo g c.trace C) : (c.map g).map F = c.map (F ∘ g) := by
  have hc : IsCompact c.trace :=
    isCompact_Icc.image_of_continuousOn (N5_2Fin.continuousOn_run c)
  exact N7_3Base.curve_map_map hc (hc.image hg) (hF.mono (image_subset_iff.2 hm))
    hg.continuousOn (mapsTo_image _ _) subset_rfl

private theorem exchange_target422 {d x : ℝ} (hd : d ≠ 0) (hdx : d⁻¹ = -x) (z : Sph) :
    exchange (targetMap d z) = translate x (exchange z) := by
  have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have hdxc : (d:ℂ)⁻¹ = -(x:ℂ) := by exact_mod_cast hdx
  have htr : ∀ q : ℂ, translate x (pt q) = pt (q + x) := fun q => rfl
  cases z using OnePoint.rec with
  | infty =>
    change exchange (pt (d:ℂ)) = translate x (exchange pole)
    rw [N35_3.exchange_pole, htr, N35_3.exchange_pt hdc, hdxc, neg_neg, zero_add]
  | coe w =>
    change exchange (if w = -(d:ℂ) then pole else pt ((d:ℂ)*w/((d:ℂ)+w)))
      = translate x (exchange (pt w))
    by_cases hw : w = -(d:ℂ)
    · have hw0 : w ≠ 0 := by rw [hw]; exact neg_ne_zero.2 hdc
      rw [if_pos hw, N35_3.exchange_pole, N35_3.exchange_pt hw0, htr, hw, inv_neg, neg_neg, hdxc,
        neg_add_cancel]
    rw [if_neg hw]
    by_cases hw0 : w = 0
    · rw [hw0, mul_zero, zero_div, N35_3.exchange_zero]
      rfl
    have hsum : (d:ℂ) + w ≠ 0 := fun h => hw (by linear_combination h)
    rw [N35_3.exchange_pt (div_ne_zero (mul_ne_zero hdc hw0) hsum), N35_3.exchange_pt hw0, htr]
    congr 1
    have h1 : (x:ℂ) = -(d:ℂ)⁻¹ := by rw [hdxc, neg_neg]
    rw [h1]
    field_simp
    ring

/-- The prefix conjunct of the move statement, for every word fitting the translated wall data. -/
theorem move422_prefix (K : ℝ) (w : Word) (U : Region) (a y e : Sph) (f : SphereMap) (x : ℝ)
    (hK : 4 < K) (hw : w.legal) (hf : StripChart f U a y) (he : e ∈ frontier half)
    (hne : e ≠ pt 0) (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) (hj : Junction422 K)
    (hc : ((Base422 K w e).outerSteps K).connectorTo (dual K) x)
    (h353 : ∀ c : Word, c.branching K → ∀ (V : Region) (s t : Sph) (g : SphereMap),
      StripChart g V s t → (∀ d : ℝ, d ≠ 0 → boundaryGraph K c d) ∧
        ∀ v ∈ closure half, ∀ u ∈ closure half, u ≠ v → ∀ᵐ h ∂c.field K,
          agreeToSplit V (g v) (g u) ((targetBranch K c v h).map g)
            ((targetBranch K c u h).map g))
    (v : Word) (hv : Fits422 K v (M422 K w e x)) :
    ∀ᵐ h ∂w.field K,
      ((old422 K v (H422 K e x h)).map (F422 e x f)).Prefix (Q422 K w e f h) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hτc, hτi, hτm⟩ := recentre_facts422 e he hne
  set τ : SphereMap := if e = pole then id else targetMap (value e).re with hτ
  set A := Base422 K w e with hA
  set h' : HField → HField := fun h => if e = pole then h else targetField K (value e).re h
    with hh'
  set G : SphereMap := f ∘ τ with hG
  have hex := N17_2Raw.mapsTo_exchange
  have hexc : Continuous exchange := N35_3.continuous_exchange
  have hGc : ContinuousOn G (closure half) := hf.1.1.2.comp hτc.continuousOn hτm
  have hGi : InjOn G (closure half) := hf.2.comp hτi.injOn hτm
  have hfin : e ≠ pole → ∃ r : ℝ, r ≠ 0 ∧ e = pt (r:ℂ) ∧ (value e).re = r := by
    intro hp
    obtain h | ⟨r, hr'⟩ := N17_2Far.frontier_half_cases he
    · exact absurd h hp
    refine ⟨r, ?_, hr', by rw [hr']; rfl⟩
    rintro rfl
    exact hne (by rw [hr']; norm_num)
  have hAlegal : A.legal := by
    by_cases hp : e = pole
    · rw [hA, show Base422 K w e = w from if_pos hp]
      exact hw
    obtain ⟨r, hr0, -, hre⟩ := hfin hp
    rw [hA, show Base422 K w e = w.retarget K (value e).re from if_neg hp, hre]
    exact legal_retarget422 K w hK (hr (Or.inl hp)) r hr0
  have hAbr : x ≠ 0 → A.branching K := by
    intro hx
    by_cases hp : e = pole
    · rw [hA, show Base422 K w e = w from if_pos hp]
      exact hr (Or.inr hx)
    obtain ⟨r, hr0, -, hre⟩ := hfin hp
    rw [hA, show Base422 K w e = w.retarget K (value e).re from if_neg hp, hre]
    exact branching_retarget422 hK (hr (Or.inl hp)) hr0
  have hlaw : HasLawOn (w.field K) h' (A.field K) := move422_base K w e x hK he hne hr
  -- the chord of the recentred word is guarded
  have hguard : ∀ᵐ h ∂w.field K, Guard422 K A (graphPath K A (h' h)) := by
    have h1 := ae_field422 hK0 hAlegal.1 (hj A hAlegal)
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  -- the new branch, read on the chord of the recentred word
  have hQ : ∀ h : HField, (graphPath K A (h' h)).trace ⊆ closure half →
      Q422 K w e f h = (graphPath K A (h' h)).map G := by
    intro h htr
    by_cases hp : e = pole
    · have e1 : G = f := by rw [hG, hτ, if_pos hp]; rfl
      have e2 : A = w := if_pos hp
      have e3 : h' h = h := if_pos hp
      have h0 : (pole : Sph) ≠ pt 0 := OnePoint.infty_ne_coe _
      unfold Q422 targetBranch
      rw [hp, if_neg h0, if_pos rfl, e1, e2, e3]
    obtain ⟨r, hr0, her, hre⟩ := hfin hp
    have e1 : G = f ∘ targetMap r := by rw [hG, hτ, if_neg hp, hre]
    have e2 : A = w.retarget K r := by rw [hA, show Base422 K w e = _ from if_neg hp, hre]
    have e3 : h' h = targetField K r h := by rw [hh']; simp only [if_neg hp, hre]
    have h0 : pt (r:ℂ) ≠ pt 0 := fun h =>
      hr0 (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h))
    have h1 : pt (r:ℂ) ≠ pole := OnePoint.coe_ne_infty _
    have h2 : pt (r:ℂ) ∉ half := by
      rintro ⟨z, hz, hzr⟩
      have h3 : 0 < z.im := hz
      rw [OnePoint.coe_injective hzr, Complex.ofReal_im] at h3
      exact lt_irrefl _ h3
    have h3 : (value (pt (r:ℂ))).re = r := rfl
    unfold Q422 targetBranch boundaryTarget
    rw [her, if_neg h0, if_neg h1, if_neg h2, h3, ← e2, ← e3, e1]
    have hfr : ContinuousOn f (closure half) := hf.1.1.2
    refine map_map422 _ (N35_3.continuous_targetMap hr0) hfr ?_
    have hτm' : MapsTo (targetMap r) (closure half) (closure half) := by
      have h4 := hτm
      rwa [hτ, if_neg hp, hre] at h4
    exact fun z hz => hτm' (htr hz)
  by_cases hx : x = 0
  · have hfit : Fits422 K A (M422 K w e x) := by
      have hMv := hv.2.1
      have hout : (A.outerSteps K).valid := exchange_valid422 _ _ (wallData_valid422 K A)
      refine ⟨hAlegal, hMv, fun z hz hz' => ?_⟩
      refine value_eq422 hMv hout ∅ (fun t _ => ?_) z hz hz'
      show (A.outerSteps K).value (t + x) = _
      rw [hx, add_zero]
    have hgp := graphPath_fits422 K hK0 _ _ _ hv hfit
    filter_upwards [hguard] with h hg
    have hold : old422 K v (H422 K e x h) = (graphPath K A (h' h)).map exchange := by
      have h1 : signedIn (dual K) (H422 K e x h) = h' h := by
        unfold H422
        rw [hx]
        exact signed_zero422 K (h' h)
      unfold old422
      rw [hgp, h1]
    have hF : F422 e x f = G ∘ exchange := by
      funext z
      have h1 : translate ((0:ℝ):ℂ) z = z := by
        cases z using OnePoint.rec with
        | infty => rfl
        | coe q =>
          change pt (q + ((0:ℝ):ℂ)) = pt q
          rw [Complex.ofReal_zero, add_zero]
      show f (τ (exchange (translate (x:ℂ) z))) = f (τ (exchange z))
      rw [hx, h1]
    have htr : (graphPath K A (h' h)).trace ⊆ closure half := hg.1
    have h2 : ((graphPath K A (h' h)).map exchange).map (G ∘ exchange)
        = (graphPath K A (h' h)).map G := by
      rw [map_map422 _ hexc (hGc.comp hexc.continuousOn hex) (fun z hz => hex (htr hz))]
      congr 1
      funext z
      show G (exchange (exchange z)) = G z
      rw [N3_2.exchange_exchange]
    rw [hold, hF, h2, hQ h htr]
    exact ⟨1, unitInterval.one_mem, N1_1.part_zero_one _⟩
  -- the change of target
  set d : ℝ := -x⁻¹ with hd
  have hd0 : d ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx)
  have hdx : d⁻¹ = -x := by rw [hd, inv_neg, inv_inv]
  have hbr := hAbr hx
  obtain ⟨hbg, hsplit⟩ := h353 A hbr half pole (pt 0) exchange N15_7.stripChart_exchange
  obtain ⟨hdleg, hdgraph, hdlaw⟩ := hbg d hd0
  set Ad := A.retarget K d with hAd
  have hfit : Fits422 K Ad (M422 K w e x) := by
    have hMv := hv.2.1
    have hout : (Ad.outerSteps K).valid := exchange_valid422 _ _ (wallData_valid422 K Ad)
    obtain ⟨F, hF⟩ := outer_retarget422 K A hK0 hAlegal.1 d hd0
    refine ⟨hdleg, hMv, fun z hz hz' => ?_⟩
    refine value_eq422 hMv hout F (fun t ht => ?_) z hz hz'
    show (A.outerSteps K).value (t + x) = _
    rw [hAd, hF t ht, hdx, sub_neg_eq_add]
  have hgp := graphPath_fits422 K hK0 _ _ _ hv hfit
  have htlaw : HasLawOn (A.field K) (targetField K d) (Ad.field K) := by
    have h1 : AEMeasurable (targetField K d) (A.field K) :=
      measurable_snd.comp_aemeasurable hdlaw.1
    refine ⟨h1, ?_⟩
    have h2 := congrArg (Measure.map Prod.snd) hdlaw.2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hdlaw.1,
      N4_1.paired_snd' hK0 hdleg.1] at h2
    exact h2
  have hguardd : ∀ᵐ h ∂w.field K,
      Guard422 K Ad (graphPath K Ad (targetField K d (h' h))) := by
    have h1 := ae_field422 hK0 hdleg.1 (hj Ad hdleg)
    rw [← htlaw.2] at h1
    have h2 := ae_of_ae_map htlaw.1 h1
    rw [← hlaw.2] at h2
    exact ae_of_ae_map hlaw.1 h2
  have hreal : ∀ t : ℝ, realPt t ∈ closure half := N19_2.realPt_mem_closure
  have hpole : (pole : Sph) ∈ closure half := N17_2Far.pole_mem_frontier.1
  have hagree : ∀ᵐ h ∂w.field K,
      agreeToSplit half (exchange (realPt d)) (exchange pole)
        ((targetBranch K A (realPt d) (h' h)).map exchange)
        ((targetBranch K A pole (h' h)).map exchange) := by
    have h1 := hsplit (realPt d) (hreal d) pole hpole (OnePoint.infty_ne_coe _)
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  obtain ⟨s, hs, hcum⟩ := cum_retarget422 K hK A hAlegal.1 hx hc
  filter_upwards [hguard, hguardd, hagree] with h hg hgd hag
  set P := graphPath K A (h' h) with hP
  set Pd := graphPath K Ad (targetField K d (h' h)) with hPd
  have htr : P.trace ⊆ closure half := hg.1
  have htrd : Pd.trace ⊆ closure half := hgd.1
  have hold : old422 K v (H422 K e x h) = Pd.map exchange := by
    have h1 : signedIn (dual K) (H422 K e x h) = targetField K d (h' h) := by
      unfold H422
      exact signed_target422 K x hK0 hx (h' h)
    unfold old422
    rw [hgp, h1]
  have htc : Continuous (translate (x:ℂ)) := N35_3.continuous_translate (x:ℂ)
  have htm := N7_4.mapsTo_translate_closure_half x
  set g : SphereMap := translate (x:ℂ) ∘ exchange with hgdef
  have hgc : Continuous g := htc.comp hexc
  have hdm : Continuous (targetMap d) := N35_3.continuous_targetMap hd0
  -- the branch to the new target, in the coordinates after the exchange
  have hcd : (targetBranch K A (realPt d) (h' h)).map exchange = Pd.map g := by
    have h0 : realPt d ≠ pt 0 := fun h => hd0 (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h))
    have h1 : realPt d ≠ pole := OnePoint.coe_ne_infty _
    have h2 : realPt d ∉ half := by
      rintro ⟨z, hz, hzr⟩
      have h3 : 0 < z.im := hz
      rw [OnePoint.coe_injective hzr, Complex.ofReal_im] at h3
      exact lt_irrefl _ h3
    have h3 : (value (realPt d)).re = d := rfl
    unfold targetBranch boundaryTarget
    rw [if_neg h0, if_neg h1, if_neg h2, h3]
    change (Pd.map (targetMap d)).map exchange = _
    rw [map_map422 Pd hdm hexc.continuousOn (C := univ) (mapsTo_univ _ _)]
    congr 1
    funext z
    exact exchange_target422 hd0 hdx z
  have hsplitc : (Pd.map g).toSplit half (pt (x:ℂ)) (pt 0) = Pd.map g :=
    toSplit_of_avoid422 hgc (avoid_of_guard422 hgd hx hs hcum)
  have hx1 : exchange (realPt d) = pt (x:ℂ) := by
    change exchange (pt (d:ℂ)) = _
    rw [N35_3.exchange_pt (by exact_mod_cast hd0)]
    have h1 : (d:ℂ)⁻¹ = -(x:ℂ) := by exact_mod_cast hdx
    rw [h1, neg_neg]
  have hpb : targetBranch K A pole (h' h) = P := by
    have h0 : (pole : Sph) ≠ pt 0 := OnePoint.infty_ne_coe _
    unfold targetBranch
    rw [if_neg h0, if_pos rfl]
  unfold agreeToSplit at hag
  rw [hx1, N35_3.exchange_pole, hcd, hpb, hsplitc] at hag
  have hpre : (Pd.map g).Prefix (P.map exchange) := by
    set S := sSup (insert 0 {t ∈ unitInterval |
      availableTogether half (pt (x:ℂ)) (pt 0) (P.map exchange) t}) with hS
    have hSm : S ∈ unitInterval := by
      refine ⟨le_csSup ⟨1, ?_⟩ (mem_insert _ _), csSup_le (insert_nonempty _ _) ?_⟩
      · rintro t (rfl | ht)
        exacts [zero_le_one, ht.1.2]
      · rintro t (rfl | ht)
        exacts [zero_le_one, ht.1.2]
    exact ⟨S, hSm, hag.symm⟩
  have hF : F422 e x f = G ∘ exchange ∘ translate x := rfl
  have hFc : ContinuousOn (G ∘ exchange) (closure half) := hGc.comp hexc.continuousOn hex
  have hF2c : ContinuousOn (G ∘ exchange ∘ translate x) (closure half) :=
    hFc.comp htc.continuousOn htm
  have hL : (Pd.map exchange).map (F422 e x f) = (Pd.map g).map (G ∘ exchange) := by
    rw [hF, map_map422 Pd hexc hF2c (fun z hz => hex (htrd hz)),
      map_map422 Pd hgc hFc (fun z hz => htm (hex (htrd hz)))]
    rfl
  have hR : (P.map exchange).map (G ∘ exchange) = P.map G := by
    rw [map_map422 P hexc hFc (fun z hz => hex (htr hz))]
    congr 1
    funext z
    show G (exchange (exchange z)) = G z
    rw [N3_2.exchange_exchange]
  rw [hold, hL, hQ h htr, ← hR]
  have htrP : (P.map exchange).trace = exchange '' P.trace :=
    N30_2Trace.trace_map P hexc
  refine map_prefix422 (isClosed_closure.isCompact) ?_ hFc ?_ hpre
  · rw [htrP]
    exact (image_mono htr).trans hex.image_subset
  · have h0 : P.run 0 ∈ P.trace := ⟨0, unitInterval.zero_mem, rfl⟩
    have h1 : pole ∈ P.trace := ⟨1, unitInterval.one_mem, hg.2.1⟩
    refine ⟨exchange (P.run 0), by rw [htrP]; exact mem_image_of_mem _ h0,
      exchange pole, by rw [htrP]; exact mem_image_of_mem _ h1, fun h2 => ?_⟩
    change G (exchange (exchange (P.run 0))) = G (exchange (exchange pole)) at h2
    rw [N3_2.exchange_exchange, N3_2.exchange_exchange] at h2
    exact hg.2.2.1 0 ⟨le_rfl, zero_lt_one⟩ (hGi (htr h0) (htr h1) h2)

end IGBlueprint.Lib.N42_2
