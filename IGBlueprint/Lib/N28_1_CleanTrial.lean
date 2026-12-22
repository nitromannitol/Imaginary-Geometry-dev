import IGBlueprint.Lib.N28_1_HeldHistory
import IGBlueprint.Lib.N28_1_RelativeScreen
import IGBlueprint.Lib.N20_1CompactEvent

/-! Q011 A. A fixed horizon with positive probability of a physical
repeat strictly inside the original cut disk. The hold and stopped
turn preserve original-circle avoidance throughout, and the full
restarted avoidance event covers all of the remaining fixed cap. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1CleanTrial

open N20_1 N20_1X N20_1Z N20_1ForceEvent
open N28_1TipCode N28_1RepeatScreen N28_1RelativeScreen
open N28_1InteriorHistory N28_1StartInterior N28_1HoldInterior N28_1HeldHistory

def trialEvent (T : ℝ≥0) : Set Radial := repeatEvent T ∩ (fun r=>r.past T)⁻¹' interiorHistory T

theorem measurableSet_trialEvent (T : ℝ≥0) : MeasurableSet (trialEvent T) :=
  (measurableSet_repeatEvent T).inter ((measurable_past T) (measurableSet_interiorHistory T))

theorem trialEvent_iff {r : Radial} {T : ℝ≥0} (hT : 0<T) (hW : Continuous r.W)
    (hc : Continuous r.tip) (hg : ∀ t,diskGenerated r.W t) :
    r∈trialEvent T ↔ ¬InjOn r.tip (Icc 0 T) ∧ MapsTo r.tip (Ioc 0 T) D := by
  have hcode := tipCode_eq hW hc hg
  change (¬Function.Injective (segment T r.W) ∧ r.past T∈interiorHistory T)↔_
  rw [segment_noninjective_iff hT,hcode,interiorHistory_iff hT hW hc (fun t _=>hg t)]
  exact Iff.rfl

theorem exists_pos_cleanTrial {q ρ μ : ℝ} (hq : flowing q) (hρ : -2<ρ) (hρa : ρ<avoid q) :
    ∃ H : ℝ≥0,0<H ∧ 0<OneRadial q ρ μ 0 Real.pi (trialEvent H) := by
  let x := Real.pi
  let w : ℝ := 0
  let P := OneRadial q ρ μ w x
  have hx : x∈Icc (0:ℝ) (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  obtain ⟨N,hN,d,p,hd,hp,hscreen⟩ := exists_uniform_relativeScreen (μ:=μ) hq hρ hρa
  obtain ⟨η₀, hη₀, B, hB, hBpos, hBspec⟩ := exists_turn_event (μ := μ) hq.1 hρ
  let η := min η₀ (min (d / 2) (1 / 4))
  have hη : 0 < η := lt_min hη₀ (lt_min (half_pos hd) (by norm_num))
  have hη₁ : η ≤ η₀ := min_le_left _ _
  have hη₂ : 2 * η ≤ d := by linarith [(min_le_right η₀ (min (d / 2) (1 / 4))).trans (min_le_left _ _)]
  have hη₃ : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hs, δ, hδ, c, hc, hstart⟩ := exists_pos_startEvent_interior (μ := μ) (w := w) hq hρ
  obtain ⟨L, hL, hLnear, ε, hε, hhold⟩ := held_preimages_and_interior hδ hη
  let a := s + L
  let U : ℝ≥0 := 1 / 100
  let T := U + U
  let cap := a + T
  let τ := levelStop π a cap
  let H := heldInterior s L δ c ε η
  have hH : MeasurableSet H := measurableSet_heldInterior ..
  have hHpos : 0 < P ((fun r => r.past a) ⁻¹' H) :=
    pos_heldInterior hq.1 hρ hx hδ hε hη hLnear hstart
  have hCpos : 0 < P {r | r.past a ∈ H ∧ r.rest a ∈ B} := by
    apply concat_pos hq.1 hρ hx a hH hB hHpos
    intro r hr
    have hForce := (past_mem_heldInterior.1 hr).2.2
    have hForce' : |r.oneGap a - π| < η := by
      simpa [Radial.past, Radial.rest, Radial.oneGap, a] using hForce
    exact hBpos _ _ (hForce'.le.trans hη₁)
  let E : Set Hist := cut a ⁻¹' H ∩ turnHistory a T
  have hE : MeasurableSet E := ((measurable_cut a) hH).inter (measurableSet_turnHistory a T)
  have hac : a ≤ cap := le_self_add
  have hae := ae_force_regularity (μ := μ) (w := w) hq.1 hρ hx
  have hcont : ∀ᵐ r ∂P, Continuous r.oneGap := hae.mono fun _ hr => hr.2.1
  have hgood := N20_1G.good hq.1 (μ := μ) (w := w) hρ hx
  have hτpos : 0 < P {r | τ r < cap ∧ r.past (τ r) ∈ E} := by
    refine hCpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hgood, hcont] with r hr hG hmem
    have hWr : Continuous (r.rest a).W := hr.2.2.1.comp (continuous_const.add continuous_id)
    have hGr : Continuous (r.rest a).oneGap := hG.comp (continuous_const.add continuous_id)
    obtain ⟨hspec, hlo, hhi⟩ := hBspec _ hmem.2 hWr hGr
    have hlo' : r.oneGap (a + U) < π := hlo
    have hhi' : π < r.oneGap cap := hhi
    have hlt : τ r < cap := levelStop_lt_of_crossing hG le_self_add
      (show a + U ≤ cap from by dsimp [cap, T]; gcongr; exact le_self_add) hlo' hhi'
    have haτ : a ≤ τ r := le_levelStop hac π r
    refine ⟨hlt, ?_, turnHistory_of_turn haτ hlt.le (fun t ht => ?_)⟩
    · change cut a (r.past (τ r)) ∈ H
      rw [cut_past haτ]
      exact hmem.1
    · simpa only [Radial.rest, Radial.oneGap, add_zero] using hspec t ht
  let M := relativeScreen N d
  have hM : MeasurableSet M := measurableSet_relativeScreen N d
  have hpos : 0 < P {r | τ r < cap ∧ r.past (τ r) ∈ E ∧ r.rest (τ r) ∈ M} :=
    (ENNReal.mul_pos hp.ne' hτpos.ne').trans_le
      (measure_screen_on_stopped_history hq.1 hρ hx hac hcont hM hscreen hE)
  let Hcap : ℝ≥0 := cap+(N:ℝ≥0)
  have hHcap : 0<Hcap := by dsimp [Hcap,cap,a]; positivity
  refine ⟨Hcap,hHcap,hpos.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [hgood, hae, ae_generated_rest_at_const hq.1 hρ hx s,
    ae_generated_rest_at_const hq.1 hρ hx a,
    ae_valid_rest_at_recordStop hq.1 hρ hx (recordStop_levelStop hcont π hac)]
      with r hr hF hgenS hgenA hvalid hmem
  obtain ⟨hlife, hvalid₀, hW, -⟩ := hr
  obtain ⟨-, hG, heq⟩ := hF
  obtain ⟨hτlt, ⟨hHτ, hturn⟩, hmem⟩ := hmem
  have haτ : a ≤ τ r := le_levelStop hac π r
  have hHa : r.past a ∈ H := by
    change cut a (r.past (τ r)) ∈ H at hHτ
    rwa [cut_past haτ] at hHτ
  have hrGen (u : ℝ≥0) : diskGenerated r.W u :=
    hvalid₀.2 u (by rw [hlife]; exact ENNReal.coe_lt_top)
  obtain ⟨⟨hstart',hinit⟩, hhold'⟩ := past_mem_heldInterior.1 hHa
  have hW' : Continuous (r.rest s).W := hW.comp (continuous_const.add continuous_id)
  obtain ⟨htube, hgap⟩ := holdEvent_spec hW' hhold'
  have hpre := (startEvent_spec hW (hrGen s) hδ.1 hc hstart').2
  obtain ⟨hholdI,hpre'⟩ := hhold r.W hW s (hrGen s) (fun t _=>hgenS t)
    (fun u hu => by simpa only [Radial.rest, add_zero] using htube u hu)
    (fun z hz hbad => by
      obtain ⟨y, hy, he⟩ := hpre z hz hbad
      exact ⟨y, hy, by simpa only [add_comm] using he⟩)
  let v := τ r - a
  have hv : v ≤ T := tsub_le_iff_right.2 (by simpa [cap, add_comm] using hτlt.le)
  have hav : a + v = τ r := add_tsub_cancel_of_le haτ
  have hvreal : (v : ℝ) ≤ 1 / 20 := (NNReal.coe_le_coe.2 hv).trans (by norm_num [T, U])
  have hgeom := turnHistory_spec hW hG haτ hτlt.le hturn
  have hinterior (t : ℝ≥0) (ht : t ≤ v) : r.oneGap (a + t) ∈ Ioo 0 (2 * π) := by
    have hb := (hgeom t ht).2
    exact ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩
  have ha : 0 < a := hs.trans_le le_self_add
  let ψ (u : ℝ) := r.V 0 (a + u.toNNReal)
  have hclos : |ψ 0 - r.W a - π| < η := by
    simpa only [ψ, Real.toNNReal_zero, add_zero, Radial.oneGap, Radial.rest] using hgap
  have hturnI := turn_interior hW (hrGen a) (fun t _=>hgenA t) hvreal
    (fun t ht=>(hgeom t ht).1) hη₃ hpre'
  have hlast := controlled_preimages_near_force hW (hrGen a) (hgenA v) hvreal
    (fun t ht => (hgeom t ht).1) (force_deriv_on_segment hG heq ha hinterior)
    (fun u hu => hinterior u.toNNReal ((Real.toNNReal_le_iff_le_coe).2 hu.2))
    hη hη₃ hη₂ hclos hpre'
  have hlast' : ∀ z ∈ closure D, r.inv (τ r) z ∉ D → z ∈ ball (cis (r.V 0 (τ r))) d := by
    simpa only [ψ, Real.toNNReal_coe, hav, Radial.inv] using hlast
  have hWr : Continuous (r.rest (τ r)).W := RadSew.continuous_shiftW hW (τ r)
  have hlife' : (r.rest (τ r)).life = ⊤ := by simp [Radial.rest, hlife]
  have hrgen (u : ℝ≥0) : diskGenerated (RadSew.shiftW r.W (τ r)) u :=
    hvalid.2 u (by rw [hlife']; exact ENNReal.coe_lt_top)
  have hc : Continuous r.tip := continuousOn_univ.1 (by simpa [hlife] using hvalid₀.1)
  have hcR : Continuous (r.rest (τ r)).tip := by
    apply continuousOn_univ.1
    have he : {t : ℝ≥0 | (t : ℝ≥0∞) < (r.rest (τ r)).life} = univ := by simp [hlife']
    rw [← he]
    exact hvalid.1
  have hcode := tipCode_eq hWr hcR hrgen
  have hgapτ : r.oneGap (τ r) = π := gap_eq_at_levelStop hG hτlt
  have hpoint : cis ((r.rest (τ r)).W 0+Real.pi)=cis (r.V 0 (τ r)) := by
    change cis (r.W (τ r+0)+Real.pi)=cis (r.V 0 (τ r))
    rw [add_zero,←hgapτ]
    simp [Radial.oneGap]
  have hscreen' : r.rest (τ r)∈screen N d (cis (r.V 0 (τ r))) := by
    change r.rest (τ r)∈screen N d (cis ((r.rest (τ r)).W 0+Real.pi)) at hmem
    rwa [hpoint] at hmem
  obtain ⟨hrep,havoid⟩ := (screen_iff hN hcode).1 hscreen'
  have hread (t : ℝ≥0) : r.tip (τ r+t)=r.inv (τ r) ((r.rest (τ r)).tip t) :=
    RadSew.radialTip_add hW (hrGen (τ r)).1 (hrgen t).1
  have htailI (t : ℝ≥0) (ht : t≤(N:ℝ≥0)+1) : r.tip (τ r+t)∈D := by
    rw [hread t]
    by_contra hbad
    have hz := RadSew.tip_mem_closure hWr (hrgen t)
    have h := hlast' _ hz hbad
    have h' : ‖(r.rest (τ r)).tip t - cis (r.V 0 (τ r))‖ < d := by
      rw [← dist_eq_norm]
      exact mem_ball.1 h
    exact (not_lt_of_ge (havoid t ht)) h'
  have hΙ := (interiorHistory_iff hs hW hc (fun t _=>hrGen t)).1 hinit
  refine (trialEvent_iff hHcap hW hc hrGen).2 ⟨?_,?_⟩
  · intro hi
    apply hrep
    intro x hx' y hy' he
    have hX : τ r+x∈Icc 0 Hcap := ⟨bot_le,add_le_add hτlt.le hx'.2⟩
    have hY : τ r+y∈Icc 0 Hcap := ⟨bot_le,add_le_add hτlt.le hy'.2⟩
    have hh := hi hX hY (by rw [hread,hread,he])
    exact add_left_cancel hh
  · intro t ht
    by_cases hts : t≤ s
    · exact hΙ ⟨ht.1,hts⟩
    by_cases hta : t≤a
    · let v := t-s
      have hv : v≤L := tsub_le_iff_right.2 (by simpa [a,add_comm] using hta)
      have he : s+v=t := add_tsub_cancel_of_le (le_of_not_ge hts)
      rw [←he]
      exact hholdI v hv
    by_cases htt : t≤τ r
    · let u := t-a
      have hu : u≤v := tsub_le_tsub_right htt a
      have he : a+u=t := add_tsub_cancel_of_le (le_of_not_ge hta)
      rw [←he]
      exact hturnI u hu
    · let u := t-τ r
      have he : τ r+u=t := add_tsub_cancel_of_le (le_of_not_ge htt)
      have hu : u≤(N:ℝ≥0)+1 := by
        apply tsub_le_iff_right.2
        calc t≤Hcap := ht.2
          _≤(N:ℝ≥0)+1+τ r := by
            dsimp [Hcap,cap,T,U]
            have ha' : (a:ℝ)≤τ r := by exact_mod_cast haτ
            have hr : (a:ℝ)+(1/100+1/100)+(N:ℝ)≤(N:ℝ)+1+(τ r:ℝ) := by linarith
            exact_mod_cast hr
      rw [←he]
      exact htailI u hu


/-- The same duration and positive lower probability work in every
rotation of the antipodal start. -/
theorem exists_uniform_cleanTrial {q ρ μ : ℝ} (hq : flowing q) (hρ : -2<ρ) (hρa : ρ<avoid q) :
    ∃ H : ℝ≥0,0<H ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ w : ℝ,p≤OneRadial q ρ μ w Real.pi (trialEvent H) := by
  obtain ⟨H,hH,hpos⟩ := exists_pos_cleanTrial (μ:=μ) hq hρ hρa
  have hx : Real.pi∈Icc (0:ℝ) (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  refine ⟨H,hH,_,hpos,fun w=>measure_le_of_rotate hq.1 hρ hx
    (measurableSet_trialEvent H) (measurableSet_trialEvent H) ?_⟩
  intro r s hrl hrv hrc hsl hsv hsc hw hr
  have hgR (t : ℝ≥0) := hrv.2 t (by rw [hrl];exact ENNReal.coe_lt_top)
  have hgS (t : ℝ≥0) := hsv.2 t (by rw [hsl];exact ENNReal.coe_lt_top)
  have hcR : Continuous r.tip := continuousOn_univ.1 (by simpa [hrl] using hrv.1)
  have hcS : Continuous s.tip := continuousOn_univ.1 (by simpa [hsl] using hsv.1)
  have hrot (t : ℝ≥0) : s.tip t=cis w*r.tip t := by
    change radialTip s.W t=_
    rw [hw] at hgS ⊢
    exact radialTip_rotate hrc (hgR t) w (hgS t)
  obtain ⟨hrep,hI⟩ := (trialEvent_iff hH hrc hcR hgR).1 hr
  refine (trialEvent_iff hH hsc hcS hgS).2 ⟨?_,?_⟩
  · intro hi
    apply hrep
    intro a ha b hb he
    apply hi ha hb
    rw [hrot,hrot,he]
  · intro t ht
    apply mem_ball_zero_iff.2
    rw [hrot,norm_mul,norm_cis,one_mul]
    exact mem_ball_zero_iff.1 (hI ht)

end IGBlueprint.Lib.N28_1CleanTrial

#print axioms IGBlueprint.Lib.N28_1CleanTrial.trialEvent
#print axioms IGBlueprint.Lib.N28_1CleanTrial.measurableSet_trialEvent
#print axioms IGBlueprint.Lib.N28_1CleanTrial.trialEvent_iff
#print axioms IGBlueprint.Lib.N28_1CleanTrial.exists_pos_cleanTrial

#print axioms IGBlueprint.Lib.N28_1CleanTrial.exists_uniform_cleanTrial
