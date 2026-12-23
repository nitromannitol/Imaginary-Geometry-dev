import IGBlueprint.Lib.N79_1FedPtrApt
import IGBlueprint.Lib.N4_5D
import IGBlueprint.Lib.N62_6FinLnk
import IGBlueprint.Lib.N79_1FedRwlTra

/-!
# Chords of the half-plane as paths across the disc, and the common clock

`crs_of`: a simple chord from 0 to `∞` which misses 1 and -1 is in round coordinates a path across the disc (`Crs`). `clock_of`: if a piece of the simple curve `K`,
read by a map, is an arc of the simple curve `N`, then there is a continuous function of the time which on the piece gives the time of `N`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPtr

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu (crossRange)
open IGBlueprint.Lib.N18_1Fin (rch rch_cont rch_zero rch_one range_rch range_ball not_range im_real run_mem')

theorem round_half {w : ℂ} (hw : ‖w‖ < 1) : ∃ z ∈ IGBlueprint.H, IGBlueprint.cayley (pt z) = w := by
  obtain ⟨z, hz, e⟩ := N5_3Fin.ofRound_mem_half (mem_ball_zero_iff.2 hw)
  exact ⟨z, hz, by rw [show pt z = N5_3Fin.ofRound w from e]; exact N5_3Fin.toRound_ofRound w⟩

/-- **A chord in round coordinates.** -/
theorem crs_of {L : Curve} (hs : L.Simple) (h0 : L.run 0 = pt 0) (h1 : L.run 1 = pole) (hh : L.trace ⊆ closure half) (hp : realPt 1 ∉ L.trace)
    (hn : realPt (-1) ∉ L.trace) : Crs (rch L) where
  cont := (rch_cont ⟨h0, h1, hh⟩).continuousOn
  zero := rch_zero ⟨h0, h1, hh⟩
  one := rch_one ⟨h0, h1, hh⟩
  inj := fun s hs' t ht e => hs hs' ht (N5_3Fin.injOn_toRound (hh (run_mem' L s)) (hh (run_mem' L t)) e)
  disc := range_ball ⟨h0, h1, hh⟩
  up := ⟨_, N5_3Fin.norm_real_round (-1), by rw [show N5_3Fin.toRound = IGBlueprint.cayley from rfl, im_real]; norm_num, not_range ⟨h0, h1, hh⟩ (N9_8.realPt_mem_closure_half _) hn⟩
  down := ⟨_, N5_3Fin.norm_real_round 1, by rw [show N5_3Fin.toRound = IGBlueprint.cayley from rfl, im_real]; norm_num, not_range ⟨h0, h1, hh⟩ (N9_8.realPt_mem_closure_half _) hp⟩
  side := fun w hw hw' => by
    have hc : halfChord L := ⟨h0, h1, hh⟩
    obtain ⟨z, hz, rfl⟩ := round_half (mem_ball_zero_iff.1 hw)
    have hzn : z ∈ IGBlueprint.H \ L.finiteTrace := ⟨hz, fun h => hw' (by rw [range_rch]; exact ⟨_, h, rfl⟩)⟩
    obtain ⟨x, hx, hnear⟩ := N4_5D.first_contact hs h1 hh hzn
    set A := connectedComponentIn (IGBlueprint.H \ L.finiteTrace) z with hA
    have hAs : A ⊆ IGBlueprint.H \ L.finiteTrace := connectedComponentIn_subset _ _
    have hcc : ContinuousOn (fun z : ℂ => IGBlueprint.cayley (pt z)) {z : ℂ | 0 ≤ z.im} :=
      N5_3Fin.continuousOn_toRound.comp OnePoint.continuous_coe.continuousOn fun z hz => N6_1.pt_mem_closure_half' hz
    have hAi : A ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (show 0 < z.im from (hAs hz).1)
    refine ⟨(fun z : ℂ => IGBlueprint.cayley (pt z)) '' A, isPreconnected_connectedComponentIn.image _ (hcc.mono hAi), ⟨z, mem_connectedComponentIn hzn, rfl⟩, ?_, ?_,
      IGBlueprint.cayley (realPt x), ?_, N5_3Fin.norm_real_round x, not_range hc (N9_8.realPt_mem_closure_half _) hx⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact N5_3Fin.toRound_mem_ball (N4_5.pt_mem_half (hAs hv).1)
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      exact not_range hc (subset_closure (N4_5.pt_mem_half (hAs hv).1)) (hAs hv).2
    · have h2 : ContinuousWithinAt (fun z : ℂ => IGBlueprint.cayley (pt z)) A (x : ℂ) := (hcc _ (show 0 ≤ ((x : ℝ) : ℂ).im by simp)).mono hAi
      refine h2.mem_closure_image (Metric.mem_closure_iff.2 fun r hr => ?_)
      obtain ⟨v, hv, -, hvA⟩ := hnear r hr
      exact ⟨v, hvA, by rw [dist_comm]; exact hv⟩

/-- **The common clock.** -/
theorem clock_of {K N : Curve} (hK : K.Simple) (hN : N.Simple) {u v σ : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (hσ : σ ∈ Ioo u v) {m : Sph → Sph}
    (hmc : ContinuousOn m (K.run '' Icc u v)) (hmi : InjOn m (K.run '' Icc u v)) (hs : ((K.part u v).map m).subarc N) :
    ∃ a ∈ Ioo u σ, ∃ b ∈ Ioo σ v, ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧ (∀ t ∈ Icc a b, N.run (φ t) = m (K.run t)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, φ t = φ σ → t = σ := by
  have huv := hσ.1.trans hσ.2
  have hAt : (K.part u v).trace = K.run '' Icc u v := N15_1.trace_part K hu huv.le hv
  rw [← hAt] at hmc hmi
  have hAc : IsCompact (K.part u v).trace := N4_1.isCompact_trace _
  have hAs : (K.part u v).Simple := N4_5B.simple_part hK hu huv hv
  set R := (K.part u v).map m with hR
  obtain ⟨κ, hκ, hrun⟩ := N62_7Fin.map_clock hAs hmc
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hRt : R.trace = m '' (K.part u v).trace := by
    have h1 : ContinuousOn (fun s => m ((K.part u v).run s)) (Icc 0 1) := hmc.comp (N17_2Window.continuous_run _).continuousOn fun s hs => ⟨s, hs, rfl⟩
    rw [hR, show (K.part u v).map m = Curve.ofFun fun s => m ((K.part u v).run s) from rfl, N5_2.trace_ofFun h1]
    show _ = m '' ((K.part u v).run '' _)
    rw [image_image]
  obtain ⟨p, hp, r, hr, hRN⟩ := hs
  have hRr : R.trace = N.run '' Icc p r := by rw [← hRN, N15_1.trace_part N hp.1 hr.1 hr.2]
  have e0 : N.run p = m (K.run u) := by
    have := hrun 0 i0
    rwa [hκ.zero, show (K.part u v).run 0 = K.run u from N31_6.start_part K u v, ← hR, ← hRN, show (N.part p r).run 0 = N.run p from N31_6.start_part N p r] at this
  have e1 : N.run r = m (K.run v) := by
    have := hrun 1 i1
    rwa [hκ.one, show (K.part u v).run 1 = K.run v from N31_6.finish_part K u v, ← hR, ← hRN, show (N.part p r).run 1 = N.run r from N31_6.finish_part N p r] at this
  have hsub : Icc p r ⊆ Icc 0 1 := Icc_subset_Icc hp.1 hr.2
  have hNi : InjOn N.run (Icc p r) := hN.mono hsub
  have hNc := N62_6Fin.cont_invFunOn isCompact_Icc (N17_2Window.continuous_run N).continuousOn hNi
  set f : ℝ → ℝ := fun t => Function.invFunOn N.run (Icc p r) (m (K.run t)) with hf
  have hmem : ∀ t ∈ Icc u v, m (K.run t) ∈ N.run '' Icc p r := fun t ht => by
    rw [← hRr, hRt, hAt]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have fm : ∀ t ∈ Icc u v, f t ∈ Icc p r := fun t ht => Function.invFunOn_mem (hmem t ht)
  have fe : ∀ t ∈ Icc u v, N.run (f t) = m (K.run t) := fun t ht => Function.invFunOn_eq (hmem t ht)
  have fc : ContinuousOn f (Icc u v) := by
    refine hNc.comp ((hAt ▸ hmc).comp (N17_2Window.continuous_run K).continuousOn fun t ht => ⟨t, ht, rfl⟩) hmem
  have fi : InjOn f (Icc u v) := fun s hs t ht e => by
    have h1 : m (K.run s) = m (K.run t) := by rw [← fe s hs, ← fe t ht, e]
    exact hK ⟨hu.trans hs.1, hs.2.trans hv⟩ ⟨hu.trans ht.1, ht.2.trans hv⟩ (hmi (hAt ▸ ⟨s, hs, rfl⟩) (hAt ▸ ⟨t, ht, rfl⟩) h1)
  have fu : f u = p := hNi (fm u ⟨le_rfl, huv.le⟩) ⟨le_rfl, hr.1⟩ ((fe u ⟨le_rfl, huv.le⟩).trans e0.symm)
  have fv : f v = r := hNi (fm v ⟨huv.le, le_rfl⟩) ⟨hr.1, le_rfl⟩ ((fe v ⟨huv.le, le_rfl⟩).trans e1.symm)
  have hσI := Ioo_subset_Icc_self hσ
  -- a smaller piece, with inner end points
  set a := (u + σ) / 2 with ha
  set b := (σ + v) / 2 with hb
  have hσ1 := hσ.1
  have hσ2 := hσ.2
  have a1 : u < a := by rw [ha]; linarith
  have a2 : a < σ := by rw [ha]; linarith
  have b1 : σ < b := by rw [hb]; linarith
  have b2 : b < v := by rw [hb]; linarith
  have a0 : 0 < a := hu.trans_lt a1
  have b0 : 0 < 1 - b := by linarith
  have iab : Icc a b ⊆ Icc u v := Icc_subset_Icc a1.le b2.le
  have fa : f a < f σ := by
    refine lt_of_not_ge fun h => ?_
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc a1.le (fc.mono (Icc_subset_Icc le_rfl (a2.le.trans hσ2.le))) (show f σ ∈ Icc (f u) (f a) from ⟨fu ▸ (fm σ hσI).1, h⟩)
    have := fi ⟨hs.1, hs.2.trans (a2.le.trans hσ2.le)⟩ hσI e
    rw [this] at hs; exact a2.not_ge hs.2
  have fb : f σ < f b := by
    refine lt_of_not_ge fun h => ?_
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc b2.le (fc.mono (Icc_subset_Icc (hσ1.le.trans b1.le) le_rfl)) (show f σ ∈ Icc (f b) (f v) from ⟨h, fv ▸ (fm σ hσI).2⟩)
    have := fi ⟨(hσ1.le.trans b1.le).trans hs.1, hs.2⟩ hσI e
    rw [this] at hs; exact b1.not_ge hs.1
  have fa0 : 0 ≤ f a := hp.1.trans (fm a ⟨a1.le, a2.le.trans hσ2.le⟩).1
  have fb1 : f b ≤ 1 := (fm b ⟨hσ1.le.trans b1.le, b2.le⟩).2.trans hr.2
  have hab : a ≤ b := a2.le.trans b1.le
  set φ : ℝ → ℝ := fun t => f (max a (min b t)) - (1 - min t a / a) * f a + (max t b - b) / (1 - b) * (1 - f b) with hφ
  have φm : ∀ t ∈ Icc a b, φ t = f t := fun t ht => by
    simp only [hφ, min_eq_right ht.2, max_eq_right ht.1, min_eq_right ht.1, max_eq_right ht.2, div_self a0.ne']; ring
  have φl : ∀ t ≤ a, φ t = t / a * f a := fun t ht => by
    simp only [hφ, min_eq_right (ht.trans hab), max_eq_left ht, min_eq_left ht, max_eq_right (ht.trans hab)]; ring
  have φh : ∀ t, b ≤ t → φ t = f b + (t - b) / (1 - b) * (1 - f b) := fun t ht => by
    simp only [hφ, min_eq_left ht, max_eq_right hab, min_eq_right (hab.trans ht), max_eq_left ht, div_self a0.ne']; ring
  have rl : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 (f a) := fun t ht => by
    rw [φl t ht.2]
    have h1 : t / a ≤ 1 := (div_le_one a0).2 ht.2
    have h2 : 0 ≤ t / a := div_nonneg ht.1 a0.le
    exact ⟨mul_nonneg h2 fa0, by nlinarith⟩
  have rh : ∀ t ∈ Icc b 1, φ t ∈ Icc (f b) 1 := fun t ht => by
    rw [φh t ht.1]
    have h1 : (t - b) / (1 - b) ≤ 1 := (div_le_one b0).2 (by linarith [ht.2])
    have h2 : 0 ≤ (t - b) / (1 - b) := div_nonneg (by linarith [ht.1]) b0.le
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨a, ⟨a1, a2⟩, b, ⟨b1, b2⟩, φ, ?_, by rw [φl 0 a0.le, zero_div, zero_mul], ?_, fun t ht => ?_, fun t ht => by rw [φm t ht]; exact fe t (iab ht), fun t ht e => ?_⟩
  · have h1 : Continuous fun t : ℝ => f (max a (min b t)) := (fc.mono iab).comp_continuous (by fun_prop) fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    exact ((h1.sub ((continuous_const.sub ((continuous_id.min continuous_const).div_const _)).mul continuous_const)).add
      ((((continuous_id.max continuous_const).sub continuous_const).div_const _).mul continuous_const)).continuousOn
  · rw [φh 1 (by linarith), div_self b0.ne']; ring
  · rcases le_total t a with h | h
    · have := rl t ⟨ht.1, h⟩; exact ⟨this.1, this.2.trans (fa.le.trans (fb.le.trans fb1))⟩
    · rcases le_total t b with h' | h'
      · rw [φm t ⟨h, h'⟩]; exact hsub (fm t (iab ⟨h, h'⟩))
      · have := rh t ⟨h', ht.2⟩; exact ⟨fa0.trans (fa.le.trans (fb.le.trans this.1)), this.2⟩
  · rw [φm σ ⟨a2.le, b1.le⟩] at e
    rcases le_total t a with h | h
    · have := (rl t ⟨ht.1, h⟩).2; linarith
    · rcases le_total t b with h' | h'
      · rw [φm t ⟨h, h'⟩] at e; exact fi (iab ⟨h, h'⟩) hσI e
      · have := (rh t ⟨h', ht.2⟩).1; linarith

end IGBlueprint.Lib.N79_1FedPtr
