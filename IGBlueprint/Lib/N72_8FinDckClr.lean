import IGBlueprint.Lib.N72_8FinDckCal
import IGBlueprint.Lib.N72_8FinDckTst
import IGBlueprint.Lib.N72_8FinMir
import IGBlueprint.Lib.N72_6FinCarWlk

/-!
# Node 72.8, the deck lemma

`deck`: at the critical weight, let `B` run along `up ∘ A` with the clock `μ`. A walk of the angle `θ` along `A` for the moved tests `dS S (dual K) π`, whose chart sends no real
point to the pole, is a walk of the angle `θ + π` along `B` for the tests `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated WalkTests passageField)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {A B R : Curve} {f : SphereMap} {a : ℂ → ℝ} {v c : ℝ} {μ : ℝ → ℝ} {θ : ℝ}

/-- The turn along a curve is continuous. -/
theorem ph_run (hAs : A.Simple) (hAh : halfChord A) (hBs : B.Simple) (hBh : halfChord B) (h : Rides A B v c μ) {t : ℝ} (ht : t ∈ Icc v c) :
    ContinuousWithinAt ph (closure half) (A.run (μ t)) := by
  obtain ⟨w, e1, e2, e3⟩ := inner_pt hAs hAh (h.maps ht)
  have e4 : B.run t ≠ pole := fun e => (ht.2.trans_lt h.one).ne (hBs ⟨h.pos.trans ht.1, (ht.2.trans_lt h.one).le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hBh.2.1.symm))
  have e5 : up (pt w) = pt (value (B.run t)) := (congrArg up e1).symm.trans ((h.run t ht).symm.trans (N17_2Chart.pt_value e4).symm)
  rw [e1]
  exact ph_cont e2 e3 e5

/-- **The chart one turn up has the right argument.** -/
theorem cal_up (hAs : A.Simple) (hAh : halfChord A) (hBs : B.Simple) (hBh : halfChord B) (h : Rides A B v c μ)
    (hsec : ∀ α β, SecantLift A α → SecantLift B β → ∀ u u', v ≤ u → u < u' → u' ≤ c → β u u' = α (μ u) (μ u') + ph (A.run (μ u)) + ph (A.run (μ u')))
    (hfc : ContinuousOn f (closure half)) (hfm : MapsTo f half half) (hR0 : R.run 0 = pt 0) (hRs : R.trace ⊆ closure half) {l r q w : ℝ} (hl : v < l) (hlr : l < r) (hr : r < c)
    (hq : 0 ≤ q) (hw : w ≤ 1) (H : Calibrated f a A R (Ioo (μ l) (μ r)) (Ioo q w)) : Calibrated (up ∘ f) (aU f a) B R (Ioo l r) (Ioo q w) := by
  obtain ⟨α, β, hα, hβ, t, ht, o₀, ho₀, e, hcal⟩ := H
  obtain ⟨γ, hγ, -⟩ := N72_5Fin.chord_sec hBs hBh
  have hs := hsec α γ hα hγ
  have hlI : l ∈ Icc v c := ⟨hl.le, (hlr.trans hr).le⟩
  have hrI : r ∈ Icc v c := ⟨(hl.trans hlr).le, hr.le⟩
  obtain ⟨t', ht'I, rfl⟩ := intermediate_value_Icc hlr.le (h.cont.mono (Icc_subset_Icc hlI.1 hrI.2)) (Ioo_subset_Icc_self ht)
  have ht'v : t' ∈ Icc v c := ⟨hl.le.trans ht'I.1, ht'I.2.trans hr.le⟩
  have ht' : t' ∈ Ioo l r := ⟨(h.mono.lt_iff_lt hlI ht'v).1 ht.1, (h.mono.lt_iff_lt ht'v hrI).1 ht.2⟩
  have hvc : t' ∈ Ioo v c := ⟨hl.trans ht'.1, ht'.2.trans hr⟩
  have hnb : Icc v c ∈ 𝓝 t' := Icc_mem_nhds hvc.1 hvc.2
  have hph := ph_run hAs hAh hBs hBh h ht'v
  set P := ph (A.run (μ t')) with hP
  have hμ : ContinuousAt μ t' := h.cont.continuousAt hnb
  -- the turn along the curve
  have hg : Tendsto (fun s => ph (A.run (μ s))) (𝓝 t') (𝓝 P) := by
    refine hph.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(N17_2Window.continuous_run A).continuousAt.tendsto.comp hμ, ?_⟩)
    filter_upwards [hnb] with s hs using hAh.2.2 ⟨_, Ioo_subset_Icc_self (h.maps hs), rfl⟩
  -- the turn of the chart
  have ho01 : o₀ ∈ Ioo (0 : ℝ) 1 := ⟨hq.trans_lt ho₀.1, ho₀.2.trans_le hw⟩
  have hne : R.run o₀ ≠ pole := N72_6Fin.Car.run_ne hβ hR0 ho01
  set z₀ := value (R.run o₀) with hz₀
  have hzp : pt z₀ = R.run o₀ := N17_2Chart.pt_value hne
  have hz : Tendsto (fun z : ℂ => ph (f (pt z))) (𝓝[H] z₀) (𝓝 P) := by
    have k1 : Tendsto (fun z : ℂ => pt z) (𝓝[H] z₀) (𝓝[closure half] (R.run o₀)) := by
      rw [← hzp]
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto z₀).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨z, hz, rfl⟩
    have k2 := (hfc _ (hRs ⟨o₀, Ioo_subset_Icc_self ho01, rfl⟩)).tendsto.comp k1
    rw [e] at k2
    refine hph.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨k2, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure (hfm ⟨z, hz, rfl⟩)
  refine ⟨γ, β, hγ, hβ, t', ht', o₀, ho₀, (congrArg up e).trans (h.run t' ht'v).symm, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := hcal (ε / 4) (by positivity)
  have ev1 : ∀ᶠ s in 𝓝 t', s ∈ Ioo v c ∧ dist (μ s) (μ t') < δ ∧ dist (ph (A.run (μ s))) P < ε / 8 :=
    Filter.Eventually.and (Ioo_mem_nhds hvc.1 hvc.2) ((Metric.tendsto_nhds.1 hμ δ hδ).and (Metric.tendsto_nhds.1 hg _ (by positivity)))
  obtain ⟨δ₁, hδ₁, h2⟩ := Metric.eventually_nhds_iff.1 ev1
  obtain ⟨δ₂, hδ₂, h3⟩ := Metric.mem_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hz (ε / 8) (by positivity))
  refine ⟨min δ (min δ₁ δ₂), by positivity, fun s hs' s' hs'' o ho o' ho' e1 e2 z hzH hzn => ?_⟩
  set η := min δ (min δ₁ δ₂) with hη
  have k0 : η ≤ δ := min_le_left _ _
  have k1 : η ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have k2 : η ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m1, m2, m3⟩ := h2 (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs'.1, hs'.2])
  obtain ⟨n1, n2, n3⟩ := h2 (y := s') (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs'.1, hs''.1, hs''.2])
  have hsI := Ioo_subset_Icc_self m1
  have hsI' := Ioo_subset_Icc_self n1
  have m4 : dist (ph (f (pt z))) P < ε / 8 := h3 ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hzn.trans_le k2, hzH⟩
  rw [Real.dist_eq, abs_lt] at m2 m3 n2 n3 m4
  have m5 := h1 (μ s) ⟨by linarith [m2.1], by linarith [m2.2]⟩ (μ s') ⟨h.mono hsI hsI' hs''.1, by linarith [n2.2]⟩ o ⟨by linarith [ho.1], by linarith [ho.2]⟩ o'
    ⟨ho'.1, by linarith [ho'.2]⟩ (up_inj (e1.trans (h.run s hsI))) (up_inj (e2.trans (h.run s' hsI'))) z hzH (hzn.trans_le k0)
  rw [abs_lt] at m5
  rw [hs s s' hsI.1 hs''.1 hsI'.2, abs_lt]
  unfold aU
  constructor <;> linarith [m5.1, m5.2, m3.1, m3.2, n3.1, n3.2, m4.1, m4.2]

/-- The clause that the chart sends no real point to the pole. -/
def NoPole (W : SphereMap → Region → Prop) (f : SphereMap) (O : Region) : Prop := W f O ∧ ∀ y : ℝ, f (realPt y) ≠ pole

/-- `Mi.Pas`, and over the set `E` the piece of the walk is in the open half-plane. -/
def PasE (E : Set Sph) (W : SphereMap → Region → Prop) (p : ConeProfile) (T : WalkTests) (x : DiskPair) (θ : ℝ) (B : Curve) (l r : ℝ) : Prop :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan)
    (O : Region) (V : Window) (G : HField),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t → ¬p.realMark t →
      Tendsto a (𝓝[H] (y : ℂ)) (𝓝 (a y)) ∧ b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    W f O ∧
    IsOpen O ∧ onSphere V = O ∩ half ∧ G ∈ T b u ∧
    restrictField V G = restrictField V (passageField p x f a) ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = θ-π) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧ (∀ v ∈ Icc q w, f (R.run v) ∈ E → R.run v ∈ half) ∧
        Calibrated f a B R (Ioo l r) (Ioo q w)

theorem PasE.pas {E : Set Sph} {W : SphereMap → Region → Prop} {l r : ℝ} (h : PasE E W p S x θ B l r) : Mi.Pas W p S x θ B l r := by
  obtain ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, h15, c', hc', q, hq, w, hw, h16, h17, h18, -, h19⟩ := h
  exact ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, h15, c', hc', q, hq, w, hw, h16, h17, h18, h19⟩

theorem pasE_of {W : SphereMap → Region → Prop} {l r : ℝ} (h : Mi.Pas W p S x θ B l r) : PasE ∅ W p S x θ B l r := by
  obtain ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, h15, c', hc', q, hq, w, hw, h16, h17, h18, h19⟩ := h
  exact ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, h15, c', hc', q, hq, w, hw, h16, h17, h18, fun _ _ h => h.elim, h19⟩

/-- **The deck lemma.** -/
theorem deck {W : SphereMap → Region → Prop} (hW : ∀ f O, W f O → W (up ∘ f) O) {E E' : Set Sph} (hE : ∀ y, up y ∈ E' → y ∈ E) (hK : 0 < p.K) (hc : p.c = crit p.K) (hr : p.r = π * chi (dual p.K))
    (hAs : A.Simple) (hAh : halfChord A) (hBs : B.Simple) (hBh : halfChord B) (h : Rides A B v c μ)
    (hsec : ∀ α β, SecantLift A α → SecantLift B β → ∀ u u', v ≤ u → u < u' → u' ≤ c → β u u' = α (μ u) (μ u') + ph (A.run (μ u)) + ph (A.run (μ u')))
    {l r : ℝ} (hl : v < l) (hlr : l < r) (hrc : r < c) (H : PasE E (NoPole W) p (dS S (dual p.K) π) x θ A (μ l) (μ r)) : PasE E' W p S x (θ + π) B l r := by
  obtain ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h10, h10'⟩, h11, h12, h13, h14, n, hn, h15, c', hc', q, hq, w, hw, h16, h17, h18, h20, h19⟩ := H
  have hU' : up '' U ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact up_half (h2 hz)
  have hch := chord_up h1 h2
  have k1 := Mi.wk_of h1 h2 h3
  have k2 := Mi.wk_of hch hU' (inj_up h3)
  have hA := lift_up k1 h4
  have hfc : ContinuousOn f (closure half) := h1.1.2
  have hfm : MapsTo f half half := fun z hz => h2 (h1.1.1.2.2.1.mapsTo hz)
  obtain ⟨t1, ⟨t0, t2⟩, t3⟩ := h13
  have hR := t3 u.length
  rw [List.take_length] at hR
  have hV : V ≤ hWin := fun z hz => by
    have h : pt z ∈ O ∩ half := h12 ▸ (⟨z, hz, rfl⟩ : pt z ∈ onSphere V)
    exact N17_2Chart.mem_half.1 h.2
  have hlI : l ∈ Icc v c := ⟨hl.le, (hlr.trans hrc).le⟩
  have hrI : r ∈ Icc v c := ⟨(hl.trans hlr).le, hrc.le⟩
  have hsub : Icc l r ⊆ Icc v c := Icc_subset_Icc hlI.1 hrI.2
  have hq0 : 0 ≤ q := hc'.1.trans hq.1
  have hw0 : ((Outward.result (dual p.K) b u G).state.past.part q w).trace ⊆ closure half := (N6_4Fin.trace_part_sub hq0 hw.1 hw.2).trans t2
  have hreal : ∀ {y t : ℝ}, (up ∘ f) (realPt y) = realPt t → ∃ t₀ : ℝ, f (realPt y) = realPt t₀ ∧ up (realPt t₀) = realPt t := fun {y t} e => by
    have m1 : f (realPt y) ≠ pole := h10' y
    have m2 := N17_2Chart.pt_value m1
    have m3 : f (realPt y) = coverShift (-1) (realPt t) := by rw [← e]; exact (N59_2Fin.coverShift_neg 1 _).symm
    have m4 : f (realPt y) = realPt (t / (1 + 2 * π * t)) := by
      by_cases ht : (1 : ℂ) + 2 * π * t = 0
      · exfalso; apply m1
        have ht0 : (t : ℂ) ≠ 0 := fun h0 => by rw [h0] at ht; simp at ht
        rw [m3]
        show exchange (translate (fullTurn * ((-1 : ℤ) : ℂ)) (exchange (pt (t : ℂ)))) = pole
        rw [N59_2Fin.exchange_of_ne ht0, N59_2Fin.translate_pt]
        have h3 : (-(t : ℂ)⁻¹ + fullTurn * ((-1 : ℤ) : ℂ)) = 0 := by
          unfold fullTurn; push_cast; field_simp; linear_combination -ht
        rw [h3, N59_2Fin.exchange_zero]
      · rw [m3]
        have m5 : coverShift (-1) (pt (t : ℂ)) = pt (N59_2Fin.sh (-1) (t : ℂ)) := N59_2Fin.shift_eq (-1) (by push_cast; intro h0; exact ht (by linear_combination h0))
        refine m5.trans ?_
        show pt _ = pt _
        congr 1
        unfold N59_2Fin.sh; push_cast; congr 1; ring
    exact ⟨_, m4, by rw [← m4]; exact e⟩
  refine ⟨up '' U, up ∘ f, aU f a, low (dual p.K) π b, raise π u, O, V, shift G (-(π * chi (dual p.K))), hch, hU', inj_up h3, hA, low_valid h5, raise_valid h6, raise_permits h7,
    fun y hy t ht hm => ?_, fun y t ht hm => ?_, hW f O h10, h11, h12, t1, ?_, n, by rwa [raise_len], fun i hi => ?_, c', hc', q, hq, w, hw, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t₀, e1, e2⟩ := hreal ht
    obtain ⟨m1, m2⟩ := h8 y hy t₀ e1 fun h => hm ((mark_up e2).2 h)
    have ht0 : t₀ ≠ 0 := fun h0 => hm ((mark_up e2).2 (Or.inl h0))
    have ht0' : (t₀ : ℂ) ≠ 0 := by exact_mod_cast ht0
    have e3 : ph (f (pt (y : ℂ))) = (t : ℂ).arg - (t₀ : ℂ).arg := by
      rw [show f (pt (y : ℂ)) = pt (t₀ : ℂ) from e1]; exact ph_val e2
    have hpc : Tendsto (fun z : ℂ => ph (f (pt z))) (𝓝[H] (y : ℂ)) (𝓝 (ph (f (pt (y : ℂ))))) := by
      have k3 : Tendsto (fun z : ℂ => pt z) (𝓝[H] (y : ℂ)) (𝓝[closure half] (pt (y : ℂ))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨z, hz, rfl⟩
      have k4 := (hfc (pt (y : ℂ)) (N4_5.pt_mem_closure_half (by simp))).tendsto.comp k3
      have k5 : ContinuousWithinAt ph (closure half) (f (pt (y : ℂ))) := by
        rw [show f (pt (y : ℂ)) = pt (t₀ : ℂ) from e1]; exact ph_cont (by simp) ht0' e2
      refine k5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨k4, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure (hfm ⟨z, hz, rfl⟩)
    refine ⟨m1.add (hpc.const_mul 2), ?_⟩
    show b.value y + -(π * chi (dual p.K)) = _
    rw [m2, cover_up e2 ht0, hr]
    show _ = _ - _ * (a y + 2 * ph (f (pt (y : ℂ))))
    rw [e3]; ring
  · obtain ⟨t₀, e1, e2⟩ := hreal ht
    exact h9 y t₀ e1 ((mark_up e2).1 hm)
  · rw [passage_up hK hc k1 k2 h4.1, N14_1.restrictField_shift_H hV, N14_1.restrictField_shift_H hV, h14]
  · rw [raise, ← List.map_drop] at hi
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
    show m.θ + π = _
    rw [h15 m hm]; ring
  · show (Outward.result (dual p.K) (low (dual p.K) π b) (raise π u) _).state.past.part 0 c' = (Outward.result (dual p.K) (low (dual p.K) π b) ((raise π u).take n) _).state.past
    rw [← raise_take, t3 n, hR]
    exact h16
  · show ((Outward.result (dual p.K) (low (dual p.K) π b) (raise π u) _).state.past.part q w).trace ⊆ _
    rw [hR]; exact h17
  · show ((Outward.result (dual p.K) (low (dual p.K) π b) (raise π u) _).state.past.part q w).map (up ∘ f) = _
    rw [hR, ← N60_4Fin.map_comp (hfc.mono hw0) up_cont.continuousOn, h18]
    have m0 : ∀ s ∈ Icc (0 : ℝ) 1, l + (r - l) * s ∈ Icc l r := fun s hs => N47_2Fin.aff_mem hlr.le hs
    rw [N47_2Fin.part_of (d := A) (G := fun t => A.run (μ t)) hlr.le (h.cont.mono hsub) (h.mono.monotoneOn.mono hsub) fun t _ => rfl]
    have m1 : ContinuousOn (fun s => A.run (μ (l + (r - l) * s))) (Icc 0 1) :=
      (N17_2Window.continuous_run A).comp_continuousOn (h.cont.comp (by fun_prop) fun s hs => hsub (m0 s hs))
    refine (N47_2Fin.map_ofFun (F := fun s => A.run (μ (l + (r - l) * s))) m1 up_cont.continuousOn).trans ?_
    exact N1_2.ofFun_congr fun s hs => (h.run _ (hsub (m0 s hs))).symm
  · rw [hR]; exact fun o ho h => h20 o ho (hE _ h)
  · show Calibrated (up ∘ f) (aU f a) B (Outward.result (dual p.K) (low (dual p.K) π b) (raise π u) _).state.past _ _
    rw [hR]
    exact cal_up hAs hAh hBs hBh h hsec hfc hfm t0 t2 hl hlr hrc hq0 hw.2 h19

end IGBlueprint.Lib.N72_8Fin.Dck
