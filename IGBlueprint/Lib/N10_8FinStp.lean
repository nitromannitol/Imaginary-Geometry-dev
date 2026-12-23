import IGBlueprint.Lib.N10_8FinSep
import IGBlueprint.Lib.N10_8FinRst
import IGBlueprint.S10CrossData

/-!
# Node 10.8: one cut

`path_of_route`: a free route after a cut, read in the chart of the cut. `step_bound`: after its first visit
of a crosscut from which there is a high free route, a chord is exponentially unlikely to come low, jointly
with every event read off the cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (prob_chordal)

theorem zp_zp {Φ Ψ : SphereMap} (h : Zp Φ) (h' : Zp Ψ) : Zp (Φ ∘ Ψ) where
  cont := h.cont.comp h'.cont h'.maps
  injh := fun p hp q hq e => h'.injh hp hq (h.injh (h'.up hp) (h'.up hq) e)
  up := h.up.comp h'.up
  diff := by
    have h1 : MapsTo (localCoord Ψ) H H := fun z hz => by
      have h2 := h'.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
      rw [h'.pt_eq hz] at h2
      exact N17_2Chart.mem_half.1 h2
    refine (h.diff.comp h'.diff h1).congr fun z hz => ?_
    show value (Φ (Ψ (pt z))) = value (Φ (pt (localCoord Ψ z)))
    rw [h'.pt_eq hz]
  uni := fun p hp q hq e => h'.uni p hp q hq (h.uni _ (h'.maps hp) _ (h'.up hq) e)
  fib := fun y t ht hc p hp q hq => by
    have h1 : (Ψ '' t).Subsingleton := h.fib y (Ψ '' t) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨h'.maps (ht hx).1, (ht hx).2⟩) (hc.image _ (h'.cont.mono fun x hx => (ht hx).1))
    exact h'.fib (Ψ p) t (fun x hx => ⟨(ht hx).1, h1 ⟨x, hx, rfl⟩ ⟨p, hp, rfl⟩⟩) hc hp hq

theorem high_notMem {h : ℝ} {p : Sph} (hp : high h p) : p ∉ lowC (Real.exp h) := fun hn => by
  have h1 : p ∈ {z | high h z}ᶜ := by rw [N14_1.high_compl_eq_closedDisk]; exact hn
  exact h1 hp

theorem not_high {h : ℝ} {p : Sph} : ¬ high h p ↔ p ∈ lowC (Real.exp h) := by
  refine ⟨fun hn => ?_, fun hn hp => high_notMem hp hn⟩
  have h1 : p ∈ {z | high h z}ᶜ := hn
  rwa [N14_1.high_compl_eq_closedDisk] at h1

/-- The part of the half-plane outside a disk is connected. -/
theorem conn_out {R : ℝ} (hR : 0 < R) : IsPreconnected {z : ℂ | 0 < z.im ∧ R < ‖z‖} := by
  have e : {z : ℂ | 0 < z.im ∧ R < ‖z‖} = Complex.exp '' (Ioi (Real.log R) ×ℂ Ioo 0 π) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz : z ≠ 0 := fun e => by rw [e] at h1; simp at h1
      refine ⟨Complex.log z, ⟨?_, ?_⟩, Complex.exp_log hz⟩
      · show Real.log R < (Complex.log z).re
        rw [Complex.log_re]; exact Real.log_lt_log hR h2
      · show (Complex.log z).im ∈ Ioo 0 π
        rw [Complex.log_im]
        refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun e => ?_,
          Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')⟩
        exact h1.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Complex.exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo h2)
      · rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp hR]; exact h1
  rw [e]
  exact (Convex.isPreconnected (((convex_Ioi _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm))).image _
    Complex.continuous_exp.continuousOn

/-- A neighborhood of the pole contains the outside of a disk. -/
theorem out_sub {O : Set Sph} (hO : O ∈ 𝓝 pole) : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → pt z ∈ O := by
  have h2 := N9_3Fin.tendsto_pt_pole_norm.eventually hO
  rw [eventually_comap] at h2
  obtain ⟨R, hR⟩ := eventually_atTop.1 h2
  exact ⟨max R 1, by positivity, fun z hz => hR _ ((le_max_left _ _).trans hz.le) z rfl⟩

/-- A component whose closure contains the pole contains the points near the pole. -/
theorem comp_out {x : Set Sph} {U : Set Sph} (hU : IsComp (half \ x) U) (hp : pole ∈ closure U) {R : ℝ}
    (hR : 0 < R) (hx : ∀ z : ℂ, R < ‖z‖ → pt z ∉ x) : ∀ z : ℂ, 0 < z.im → R < ‖z‖ → pt z ∈ U := by
  obtain ⟨u, hu, rfl⟩ := hU
  have hO : (lowC R)ᶜ ∈ 𝓝 pole := (isClosed_lowC R).isOpen_compl.mem_nhds (pole_lowC R)
  obtain ⟨q, hq, hqU⟩ := mem_closure_iff_nhds.1 hp _ hO
  have hq1 := connectedComponentIn_subset _ _ hqU
  obtain ⟨z, hz, rfl⟩ := hq1.1
  have hzR : R < ‖z‖ := not_le.1 fun h => hq (mem_lowC.2 h)
  intro w hw hwR
  rw [connectedComponentIn_eq hqU]
  exact ((conn_out hR).image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
    ⟨z, ⟨hz, hzR⟩, rfl⟩ (by rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨v, h1, rfl⟩, hx v h2⟩) ⟨w, ⟨hw, hwR⟩, rfl⟩

theorem pole_closure {g : SphereMap} {U : Region} {x : Sph} (h : ChordChart g U x pole) : pole ∈ closure U := by
  have h1 := h.1.2.continuousWithinAt (x := pole) N17_2Chart.pole_mem
  have h2 := (h1.mono (subset_closure : half ⊆ closure half)).mem_closure_image
    (N17_2Chart.pole_mem : pole ∈ closure half)
  rw [h.2.2, h.1.1.2.2.1.image_eq] at h2
  exact h2

/-- **The component with the pole is unique.** -/
theorem comp_unique {x : Set Sph} (hx : IsClosed x) (hxp : pole ∉ x) {U V : Set Sph}
    (hU : IsComp (half \ x) U) (hV : IsComp (half \ x) V) (hUp : pole ∈ closure U)
    (hVp : pole ∈ closure V) : U = V := by
  obtain ⟨R, hR, hRx⟩ := out_sub (hx.isOpen_compl.mem_nhds hxp)
  have h1 : 0 < ((2 * R : ℝ) * Complex.I).im := by simp [hR]
  have h2 : R < ‖((2 * R : ℝ) * Complex.I)‖ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hu := comp_out hU hUp hR hRx _ h1 h2
  have hv := comp_out hV hVp hR hRx _ h1 h2
  obtain ⟨u, hu', rfl⟩ := hU
  obtain ⟨v, hv', rfl⟩ := hV
  rw [connectedComponentIn_eq hu, connectedComponentIn_eq hv]

/-- **The first visit of a closed set.** -/
theorem hit_spec {F : Set Sph} (hF : IsClosed F) (h0 : pt 0 ∉ F) {a : Stage}
    (ha : a ∈ ES (N4_6ClosedHit.closedHit F)) :
    0 < Tm (N4_6ClosedHit.closedHit F) a ∧
      (∀ s < Tm (N4_6ClosedHit.closedHit F) a, pt (a.η s) ∉ F) ∧
      pt (a.η (Tm (N4_6ClosedHit.closedHit F) a)) ∈ F := by
  have hS := N4_6ClosedHit.closedHit_valid hF
  obtain ⟨h1, h2, h3, h4⟩ := ES_spec hS ha
  have hg := (Gd.gst ha.1).1
  set T := Tm (N4_6ClosedHit.closedHit F) a with hT
  have hlt : ∀ s < T, pt (a.η s) ∉ F := by
    intro s hs hn
    have h5 := (of_hit hS ha.1 (u := s) ((ENNReal.coe_lt_coe.2 hs).trans h1) (not_disjoint_iff.2
      ⟨pt (a.η s), (mem_seg hg).2 ⟨s, le_rfl, rfl⟩, hn⟩)).2.2
    rw [h4] at h5
    exact absurd (ENNReal.coe_le_coe.1 h5) (not_le.2 hs)
  have hge : pt (a.η T) ∈ F := by
    have h5 := (later_hit hS ha (u := T) le_rfl).1
    obtain ⟨p, hp, hpf⟩ := not_disjoint_iff.1 h5
    obtain ⟨s, hs, rfl⟩ := (mem_seg hg).1 hp
    rcases hs.lt_or_eq with h | h
    · exact absurd hpf (hlt s h)
    · rwa [← h]
  refine ⟨pos_iff_ne_zero.2 fun h => ?_, hlt, hge⟩
  rw [h, hg.1.1] at hge
  exact h0 hge

/-- What is used of a completed stage. -/
structure Full (w : Word) (a : Stage) : Prop where
  facts : Facts w a
  gd : a ∈ Gd
  life : a.life = ⊤

theorem ae_full {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ a ∂stageLaw k w, Full w a := by
  have hr := N5_2.ready_of_legal hw
  filter_upwards [N8_2Fin.ae_stage hk hr, ae_Gd hk.1 hw.1, N7_2Fin.ae_facts hk hr] with a h1 h2 h3
  exact ⟨h1, h2, h3.2.2.2.2.2 hw⟩

theorem Full.lt {w : Word} {a : Stage} (h : Full w a) (t : ℝ≥0) : (t : ℝ≥0∞) < a.life := by
  rw [h.life]; exact ENNReal.coe_lt_top

theorem Full.inj {w : Word} {a : Stage} (h : Full w a) : Function.Injective a.η := fun s t e =>
  h.facts.simple.1 (h.lt s) (h.lt t) e

theorem Full.cont {w : Word} {a : Stage} (h : Full w a) : Continuous a.η :=
  N2_5.continuous_eta_of_generated h.facts.gen

theorem Full.im {w : Word} {a : Stage} (h : Full w a) (t : ℝ≥0) : 0 ≤ (a.η t).im :=
  h.facts.gen.2.1 t (h.lt t).le

theorem seg_finish {w : Word} {a : Stage} (h : Full w a) (t : ℝ≥0) :
    (a.segment t).finish = pt (a.η t) := by
  rw [N8_2Fin.segment_raw h.cont, N4_3Rep.finish_ofRaw]
  show pt (a.η ((t : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal) = _
  rw [Icc.coe_one, mul_one, Real.toNNReal_coe]

/-- **A free route in the chart of the cut.** -/
theorem path_of_route {w : Word} {a : Stage} (h : Full w a) {T : ℝ≥0} (hT : 0 < T) (him : 0 < (a.η T).im)
    {Φ : SphereMap} {R : Region} (hr : FreeRoute Φ (a.segment T) R) :
    ∃ d : ℝ → Sph, ContinuousOn d (Icc 0 1) ∧ d 0 = pt 0 ∧ d 1 = pole ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d t ∈ closure half) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Φ (a.zipChart T (d t)) ∈ R := by
  obtain ⟨U, g, δ, hU, hg, hδ, hδo, hδR⟩ := hr
  obtain ⟨V, hV, hZ⟩ := zipChart_chord (Gd.cont h.gd) h.facts.zero h.facts.gen h.life hT
  have hG := Gd.gst h.gd
  obtain ⟨hz, hz0, hzp, hzp', -, hzt⟩ := zp_stage hG hT (h.lt T)
  have hxp : pole ∉ (a.segment T).trace := fun hp => by
    obtain ⟨s, -, e⟩ := (mem_seg h.facts.gen).1 hp
    exact OnePoint.coe_ne_infty _ e
  have hUV : U = V := comp_unique (N37_3.isCompact_trace _).isClosed hxp hU hV (pole_closure hg) (pole_closure hZ)
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, δ.run t ∈ closure half := fun t ht => hδ.2.2 ⟨t, ht, rfl⟩
  have hγ : ContinuousOn (fun t => g (δ.run t)) (Icc 0 1) :=
    hg.1.2.comp (N1_2.continuousOn_run δ) hm
  obtain ⟨β, hβc, hβ, -⟩ := hz.lift one_pos hγ fun t ht => by
    rw [hZ.1.1.2.2.1.image_eq, ← hUV, ← hg.1.1.2.2.1.image_eq]
    exact ⟨_, hδo ⟨t, ht, rfl⟩, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨β, hβc, ?_, ?_, fun t ht => (hβ t ht).1, fun t ht => ?_⟩
  · refine hzt (fun s hs e => hs.ne (h.inj e)) him _ (hβ 0 h0).1 ?_
    rw [(hβ 0 h0).2, ← seg_finish h T, ← hg.2.1]
    exact congrArg g hδ.1
  · refine hzp' _ (hβ 1 h1).1 ?_
    rw [(hβ 1 h1).2, ← hg.2.2]
    exact congrArg g hδ.2.1
  · rw [(hβ t ht).2]
    exact hδR ⟨δ.run t, ⟨t, ht, rfl⟩, rfl⟩

/-- The partial sums of a restarted word. -/
theorem cum_low {w : Word} (hw : w.ordered) {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) {r : ℝ} (hr : r ≤ 0)
    (hin : ∀ σ z, 0 ≤ z → r ≤ w.cum σ z) (σ : Side) (z : ℝ) : r ≤ (N7_3Fin.pushed w W t).cum σ z := by
  rcases (N8_2Fin.pushed_cum h hw hw (fun _ _ _ => rfl) σ z).2 with h1 | ⟨p, -, -, h1⟩
  · rw [N8_2Fin.cum_pushed, show ((w.atSide σ).map fun p => if |N7_3Fin.loc σ W t p.1| ≤ z then p.2 else 0) =
      (w.atSide σ).map fun _ => 0 from List.map_congr_left fun p hp => ite_eq_right (not_le.2 (h1 p hp))]
    simpa using hr
  · rw [h1]; exact hin _ _ (abs_nonneg _)

/-- The first visit of a crosscut at an interior point. -/
theorem im_pos_of {w : Word} {a : Stage} (h : Full w a) {γ : ℝ → Sph} {b : Side → ℝ} (hγ : Wc γ b)
    (hn : ∀ s : Side, realPt (s.sign * b s) ∉ a.path.trace) {t : ℝ≥0} (ht : pt (a.η t) ∈ tr γ) :
    0 < (a.η t).im := by
  rcases hγ.cases ht with h1 | ⟨s, h1⟩
  · exact N17_2Chart.mem_half.1 h1
  · exact absurd (h1 ▸ N4_5Q.mem_finiteTrace h.facts.gen t) (hn s)

/-- **After a cut with a high route a chord rarely comes low**, jointly with the past. -/
theorem step_bound {k : ℝ} (hk : ordinary k) {r₀ B : ℝ} (hr₀ : -2 < r₀) (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {Φ : SphereMap} {γ : ℝ → Sph} {b : Side → ℝ} {h L : ℝ},
      w.legal → (∀ σ z, 0 ≤ z → r₀ ≤ w.cum σ z) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) → Zp Φ → Wc γ b →
      1 ≤ L → (∀ᵐ a ∂stageLaw k w, FreeRoute Φ (a.path.through (tr γ)) {z | high h z}) →
      ∀ {O : Set Sph}, IsOpen O → (∀ p ∈ closure half, p ∈ O → Φ p ∈ lowC (Real.exp (h - L))) →
      ∀ {E : Set Stage}, MeasurableSet E → ∀ {Q : Curve → Prop},
      (∀ᵐ a ∂stageLaw k w, a ∈ ES (N4_6ClosedHit.closedHit (tr γ)) →
        (a ∈ E ↔ Q (cutM (N4_6ClosedHit.closedHit (tr γ)) a))) →
      stageLaw k w {a | a ∈ ES (N4_6ClosedHit.closedHit (tr γ)) ∧ a ∈ E ∧ ∃ t : ℝ≥0,
        Tm (N4_6ClosedHit.closedHit (tr γ)) a < t ∧ (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ O} ≤
      ENNReal.ofReal (K * Real.exp (-c * L)) *
        stageLaw k w (ES (N4_6ClosedHit.closedHit (tr γ)) ∩ E) := by
  set r := min r₀ 0 with hr
  have hr2 : -2 < r := lt_min hr₀ (by norm_num)
  have hr0 : r ≤ 0 := min_le_right _ _
  obtain ⟨a₀, C₀, ha₀, hC₀, hdisk⟩ := disk_gen hk hr2 hB
  obtain ⟨K, c, hK, hc, hlow⟩ := low_of_disk a₀ C₀ ha₀ hC₀
  refine ⟨2 * K * Real.exp c, c, by positivity, hc,
    fun {w Φ γ b h L} hw hin hb hΦ hγ hL hrt O hO hOΦ E hE Q hEQ => ?_⟩
  have hwr := N5_2.ready_of_legal hw
  have hS := N4_6ClosedHit.closedHit_valid hγ.closed
  set S := N4_6ClosedHit.closedHit (tr γ) with hSd
  have hpos : ∀ a ∈ ES S, 0 < Tm S a := fun a ha => (hit_spec hγ.closed hγ.ne_zero ha).1
  have hall : ∀ σ z, 0 ≤ z → r ≤ w.cum σ z := fun σ z hz => (min_le_left _ _).trans (hin σ z hz)
  have hnr : ∀ σ : Side, ∀ᵐ a ∂stageLaw k w, realPt (σ.sign * b σ) ∉ a.path.trace := fun σ => by
    have h1 := no_real hk hr2 hB (s := σ) hwr hb (hγ.pos σ) (fun z hz => hall σ z hz.1)
    exact ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) h1
  refine restart_visit hk hwr hS hpos hO hE hEQ ?_
  filter_upwards [ae_full hk hw, hnr .left, hnr .right, hrt,
    ae_ready_at hk hwr (measurable_Tm hS) (measurableSet_ES hS) (fun a ha => (ES_spec hS ha).1)]
    with a hF hn1 hn2 hroute hrdy haE
  obtain ⟨hT0, hlt, hTm⟩ := hit_spec hγ.closed hγ.ne_zero haE
  obtain ⟨hTl, -, hseg, -⟩ := ES_spec hS haE
  have hG := Gd.gst haE.1
  have him : 0 < (a.η (Tm S a)).im := im_pos_of hF hγ (by rintro (_ | _); exacts [hn1, hn2]) hTm
  have hseg' : a.path.through (tr γ) = a.segment (Tm S a) := hseg.symm
  rw [hseg'] at hroute
  obtain ⟨d, hd, hd0, hd1, hdc, hdh⟩ := path_of_route hF hT0 him hroute
  obtain ⟨hZ, -⟩ := zp_stage hG hT0 hTl
  have hΨ := zp_zp hΦ hZ
  have hee : Real.exp (h - 1) < Real.exp h := Real.exp_lt_exp.2 (by linarith)
  obtain ⟨V, hV, hcov⟩ := regs_of_path hΨ.cont hd hd0 hd1 hdc (R := Real.exp h)
    (fun t ht => high_notMem (hdh t ht)) hee
  have hdr : Drv a.toDrive.realDriver (Tm S a) := ⟨contRD hG, zeroRD hG, by exact_mod_cast hT0⟩
  have hvw : a.reword w (Tm S a) = N7_3Fin.pushed w a.toDrive.realDriver (Tm S a) :=
    N8_2Fin.reword_lt hF.facts hTl
  have hv := hrdy haE
  have hvP := prob_chordal hk hv
  have hexp : Real.exp (-(L - 1)) * Real.exp (h - 1) = Real.exp (h - L) := by
    rw [← Real.exp_add]; congr 1; ring
  have hside : ∀ σ : Side, (chordal k (a.reword w (Tm S a))).real {c | ∃ p ∈ c.trace, p ∈ V σ ∧
      (Φ ∘ a.zipChart (Tm S a)) p ∈ lowC (Real.exp (-(L - 1)) * Real.exp (h - 1))} ≤
        K * Real.exp (-c * (L - 1)) := by
    intro σ
    refine hlow hk hv hΨ (Real.exp_pos _) (by linarith) (hV σ) fun x _ hx _ _ h hh => ?_
    refine hdisk _ σ.opp hv (fun σ' z _ => ?_) x hx (fun z hz => ?_) h hh
    · rw [hvw]; exact (cum_bounds hw.1 hdr hB hb σ').1 z
    · rw [hvw]; exact cum_low hw.1 hdr hr0 hall _ z
  have hsub : {c : Curve | ∃ p ∈ c.trace, p ∈ closure half ∧ a.zipChart (Tm S a) p ∈ O} ⊆
      {c | ∃ p ∈ c.trace, p ∈ V .left ∧
        (Φ ∘ a.zipChart (Tm S a)) p ∈ lowC (Real.exp (-(L - 1)) * Real.exp (h - 1))} ∪
      {c | ∃ p ∈ c.trace, p ∈ V .right ∧
        (Φ ∘ a.zipChart (Tm S a)) p ∈ lowC (Real.exp (-(L - 1)) * Real.exp (h - 1))} := by
    rintro c ⟨p, hp, hpc, hpO⟩
    have h5 : (Φ ∘ a.zipChart (Tm S a)) p ∈ lowC (Real.exp (-(L - 1)) * Real.exp (h - 1)) := by
      rw [hexp]; exact hOΦ _ (hZ.maps hpc) hpO
    have h6 : Real.exp (-(L - 1)) * Real.exp (h - 1) ≤ Real.exp (h - 1) := by
      rw [hexp]; exact Real.exp_le_exp.2 (by linarith)
    rcases hcov p hpc (lowC_mono h6 h5) with h7 | h7
    · exact Or.inl ⟨p, hp, h7, h5⟩
    · exact Or.inr ⟨p, hp, h7, h5⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k (a.reword w (Tm S a))) _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_))
  have h1 : Real.exp (-c * (L - 1)) = Real.exp c * Real.exp (-c * L) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 := hside .left
  have h3 := hside .right
  rw [h1] at h2 h3
  nlinarith

end IGBlueprint.Lib.N10_8Fin
