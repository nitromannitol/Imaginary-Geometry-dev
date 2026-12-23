import IGBlueprint.Lib.N15_8FinTarget
import IGBlueprint.Lib.N15_8FinReach
import IGBlueprint.Lib.N15_8FinFirst
import IGBlueprint.Lib.N9_4FinLnd
import IGBlueprint.Lib.N8_3FinEnd
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N29_6Plain
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N11_3FinStpB
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N11_1FinFinD

/-! 78.2, `word_law`: the stopped chord of a turned word is the stopped chord of the word. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.QWord
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.N6_3Nest

theorem rad34_exists (x : ℝ) (h : x < 1) : ∃ m, x < rad (3 / 4) m := by
  obtain ⟨m, hm⟩ := rad_exists h
  refine ⟨m, hm.trans_le ?_⟩
  unfold rad
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have : (3 / 4 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
    gcongr
    norm_num
  linarith

/-- The two stopped paths are one curve. -/
theorem follow {ψ ψ' : Sph → Sph} {E : Set Sph} {e d : Curve}
    (hψ : ContinuousOn ψ (closure half)) (hψi : InjOn ψ (closure half))
    (hψp : ∀ u ∈ closure half, ψ u ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (h0 : ψ (pt 0) ∉ E) (hfar : ∀ t : ℝ, 1 ≤ t → ψ (realPt t) ∈ E) (hfarp : ψ pole ∈ E)
    (hψ'c : ContinuousOn ψ' (closure half)) (hψ'i : InjOn ψ' (closure half))
    (hψ'p : ∀ u ∈ closure half, ψ' u ≠ pole)
    (hψ' : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → ψ' (pt (koe 1 1 z)) = ψ (pt (koe (-1) 1 z)))
    (he0 : e.run 0 = pt 0) (hd0 : d.run 0 = pt 0) (het : e.trace ⊆ closure half) (hdt : d.trace ⊆ closure half)
    (he1 : ψ (e.run 1) ∈ E) (hes : e.Simple) (hds : d.Simple)
    (hal : ∀ m, Along (koe (-1) 1) (koe 1 1) e d (rad (3 / 4) m)) :
    (e.map ψ).through (E ∪ {pole}) = (d.map ψ').through (E ∪ {pole}) := by
  have heI : MapsTo e.run unitInterval (closure half) := fun t ht => het (mem_image_of_mem _ ht)
  have hdI : MapsTo d.run unitInterval (closure half) := fun t ht => hdt (mem_image_of_mem _ ht)
  set F : ℝ → Sph := ψ ∘ e.run with hF
  set F' : ℝ → Sph := ψ' ∘ d.run with hF'
  have hFc : ContinuousOn F unitInterval := hψ.comp (run_cont e) heI
  have hF'c : ContinuousOn F' unitInterval := hψ'c.comp (run_cont d) hdI
  have hFi : InjOn F unitInterval := hψi.comp hes heI
  have hF'i : InjOn F' unitInterval := hψ'i.comp hds hdI
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hFA : ∀ t ∈ unitInterval, F t ∈ E ∪ {pole} → F t ∈ E := fun t ht h => by
    rcases h with h | h
    · exact h
    · exact absurd h (hψp _ (heI ht))
  have hFz : F 0 ∉ E := by
    show ψ (e.run 0) ∉ E
    rw [he0]; exact h0
  obtain ⟨τ, hτI, hτb, hτh, hτe⟩ := N11_1FinFin.through_spec hFc hE
  have hτA : F τ ∈ E := by
    rcases hτI.2.lt_or_eq with h | h
    · exact hFA τ hτI (hτh h)
    · rw [h]; exact he1
  have hτ0 : 0 < τ := hτI.1.lt_of_ne fun h => hFz (h ▸ hτA)
  have hin : ∀ t ∈ Ico 0 τ, ∃ z ∈ ball (0 : ℂ) 1, e.run t = pt (koe (-1) 1 z) := by
    intro t ht
    have htI : t ∈ unitInterval := ⟨ht.1, ht.2.le.trans hτI.2⟩
    have hnE : ψ (e.run t) ∉ E := fun h => hτb t htI ht.2 (Or.inl h)
    have key : ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ 0 < -1 * ζ.re) → e.run t = pt (ζ + 1) →
        ∃ z ∈ ball (0 : ℂ) 1, e.run t = pt (koe (-1) 1 z) := by
      intro ζ hζ h
      obtain ⟨z, hz, -, hze⟩ := koe_surj (σ := -1) (by norm_num) one_pos hζ
      refine ⟨z, hz, ?_⟩
      rw [h, ← hze]
      congr 1
      push_cast; ring
    rcases N15_8Fin.closure_cases (heI htI) with h | h | ⟨x, h⟩
    · exact absurd (h ▸ hfarp) hnE
    · obtain ⟨w, hw, h⟩ := h
      refine key (w - 1) (Or.inl ?_) ?_
      · have him : 0 < w.im := hw
        simpa using him
      · rw [← h]; congr 1; ring
    · have hx : x < 1 := by
        by_contra hc
        exact hnE (h ▸ hfar x (not_lt.1 hc))
      refine key ((x : ℂ) - 1) (Or.inr ⟨by simp, ?_⟩) ?_
      · simp; linarith
      · rw [h]; show pt _ = pt _; congr 1; ring
  have hcov := cover_disk (e := e) (σ := -1) (by norm_num) (rad_mono (θ := 3 / 4) (by norm_num))
    rad34_exists hτI hin
  have hstep : ∀ S ∈ Ico 0 τ, ∃ s ∈ unitInterval, ψ' (d.run s) = ψ (e.run S) ∧
      ∀ u ∈ Icc 0 s, ∃ u' ∈ Icc 0 S, ψ' (d.run u) = ψ (e.run u') := by
    intro S hS
    obtain ⟨m, hm⟩ := hcov S hS
    obtain ⟨s, hs, ⟨z, hz, hz1, hz2⟩, h3⟩ := hal m S ⟨hS.1, hS.2.le.trans hτI.2⟩ hm
    have hb : ∀ z ∈ cdisk (rad (3 / 4) m), ψ' (pt (koe 1 1 z)) = ψ (pt (koe (-1) 1 z)) := fun z hz =>
      hψ' z (mem_ball_zero_iff.2 (hz.2.trans_lt (rad_lt_one (by norm_num) m))) hz.1
    refine ⟨s, hs, by rw [hz1, hz2]; exact hb z hz, fun u hu => ?_⟩
    obtain ⟨u', hu', z', hz', h4, h5⟩ := h3 u hu
    exact ⟨u', hu', by rw [h4, h5]; exact hb z' hz'⟩
  obtain ⟨σ, hσI, hσv, hσb⟩ := reach_gen (e := e) (d := d) (A := ψ) (B := ψ') hFc hF'c hτ0 hτI hstep
  have h00 : F' 0 = F 0 := by
    have hz := hψ' 0 (mem_ball_self one_pos) (by simp)
    have hk : ∀ c : ℝ, koe c 1 0 = 0 := fun c => by simp [koe]
    rw [hk, hk] at hz
    show ψ' (d.run 0) = ψ (e.run 0)
    rw [hd0, he0]; exact hz
  have hσv' : F' σ = F τ := hσv
  have hσ0 : 0 < σ := hσI.1.lt_of_ne fun h => by
    have h1 : F 0 = F τ := by rw [← h00, h, hσv']
    exact hτ0.ne (hFi h0I hτI h1)
  have hbef : ∀ u ∈ Ico 0 σ, F' u ∉ E ∪ {pole} := by
    intro u hu
    obtain ⟨u', hu', h⟩ := hσb u hu
    have h' : F' u = F u' := h
    rw [h']
    exact hτb u' ⟨hu'.1, hu'.2.le.trans hτI.2⟩ hu'.2
  obtain ⟨τ', hτ'I, hτ'b, hτ'h, hτ'e⟩ := N11_1FinFin.through_spec hF'c hE
  have hτσ : τ' = σ := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact hτ'b σ hσI h (Or.inl (hσv' ▸ hτA))
    · exact hbef τ' ⟨hτ'I.1, h⟩ (hτ'h (h.trans_le hσI.2))
  have hmul : ∀ c ∈ unitInterval, MapsTo (fun x : ℝ => c * x) unitInterval unitInterval :=
    fun c hc x hx => unitInterval.mul_mem hc hx
  have hinj : ∀ c : ℝ, 0 < c → InjOn (fun x : ℝ => c * x) unitInterval := fun c hc x _ y _ h =>
    mul_left_cancel₀ hc.ne' h
  show (Curve.ofFun F).through (E ∪ {pole}) = (Curve.ofFun F').through (E ∪ {pole})
  rw [hτe, hτ'e, hτσ]
  refine (N29_6.ofFun_eq_of_mem_arc (P := fun x => F (τ * x)) (G := fun x => F' (σ * x))
    (hFc.comp (by fun_prop) (hmul τ hτI)) (hFi.comp (hinj τ hτ0) (hmul τ hτI))
    (hF'c.comp (by fun_prop) (hmul σ hσI)) (hF'i.comp (hinj σ hσ0) (hmul σ hσI)) ?_ ?_ ?_).symm
  · intro u hu
    rcases hu.2.lt_or_eq with h | h
    · obtain ⟨u', hu', hh⟩ := hσb (σ * u) ⟨(hmul σ hσI hu).1, by nlinarith⟩
      refine ⟨u' / τ, ⟨div_nonneg hu'.1 hτ0.le, (div_le_one hτ0).2 hu'.2.le⟩, ?_⟩
      show F (τ * (u' / τ)) = F' (σ * u)
      rw [mul_div_cancel₀ _ hτ0.ne']; exact hh.symm
    · refine ⟨1, h1I, ?_⟩
      show F (τ * 1) = F' (σ * u)
      rw [h, mul_one, mul_one, hσv']
  · show F' (σ * 0) = F (τ * 0)
    rw [mul_zero, mul_zero, h00]
  · show F' (σ * 1) = F (τ * 1)
    rw [mul_one, mul_one, hσv']

/-- **The law.** The stopped chord of `v` in `ψ'` has the law of the stopped chord of `w` in `ψ`. -/
theorem law_turned {k : ℝ} (hk : flowing k) {w v : Word} (hw : w.ready) (hv : v.ready) (h : Turned k w v)
    {ψ ψ' : Sph → Sph} {E : Set Sph}
    (hψ : ContinuousOn ψ (closure half)) (hψi : InjOn ψ (closure half))
    (hψp : ∀ u ∈ closure half, ψ u ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (h0 : ψ (pt 0) ∉ E) (hfar : ∀ t : ℝ, 1 ≤ t → ψ (realPt t) ∈ E) (hfarp : ψ pole ∈ E)
    (hψ'c : ContinuousOn ψ' (closure half)) (hψ'i : InjOn ψ' (closure half))
    (hψ'p : ∀ u ∈ closure half, ψ' u ≠ pole)
    (hψ' : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → ψ' (pt (koe 1 1 z)) = ψ (pt (koe (-1) 1 z)))
    (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → ψ (realPt (s.sign * r)) ∈ E) :
    (inChart ψ (chordal k w)).map (fun c => c.through (E ∪ {pole}))
      = (inChart ψ' (chordal k v)).map (fun c => c.through (E ∪ {pole})) := by
  have hk0 : 0 < k := hk.1
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hthr : Measurable fun c : Curve => c.through (E ∪ {pole}) := N37_3.measurable_through hE
  have hend : ∀ᵐ c ∂chordal k w, c.Simple ∧ ψ (c.run 1) ∈ E := by
    filter_upwards [N5_2.ae_chordal_simple_ready hk hw, N8_3Fin.ae_finish hko hw] with c hs hf
    refine ⟨hs, ?_⟩
    change ψ c.finish ∈ E
    by_cases hp : c.finish = pole
    · rw [hp]; exact hfarp
    obtain ⟨z, hz, him, hb⟩ := hf hp
    have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    have hzp : c.finish = realPt z.re := by
      rw [hz]; show pt z = pt (z.re : ℂ); rw [hzr]
    rw [hzp]
    rcases hb with ⟨h0', h⟩ | ⟨h0', h⟩
    · have h' := hbad .right z.re h0' (by rw [N5_1End.cum_right_eq w hw.1]; exact h)
      simpa [Side.sign] using h'
    · have hc : w.cum .left (-z.re) = InteractingSLE.Theorem14.SB.Vq.wL w.xL w.ρL z.re := by
        have h4 : w.cum .left (-z.re)
            = ∑ i : Fin w.left.length, if |w.xL i| ≤ -z.re then w.ρL i else 0 := rfl
        rw [h4, ← Finset.sum_filter]
        unfold InteractingSLE.Theorem14.SB.Vq.wL
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [abs_of_nonpos (hw.1.2.1 i), neg_le_neg_iff]
      have h' := hbad .left (-z.re) (by linarith) (hc ▸ h)
      simpa [Side.sign] using h'
  obtain ⟨hmw, hlw⟩ := N9_4Fin.field_chord (w := w) hk0 hw.1
  obtain ⟨hmv, hlv⟩ := N9_4Fin.field_chord (w := v) hk0 hv.1
  have hT : AEMeasurable (through 1 1 (chi k)) (w.field k) :=
    (N15_8Fin.measurable_through _).aemeasurable
  have hmap : ∀ (u : Word), u.ready → ∀ χ : SphereMap, ContinuousOn χ (closure half) →
      AEMeasurable (fun c : Curve => c.map χ) (chordal k u) ∧
      AEMeasurable (fun c : Curve => (c.map χ).through (E ∪ {pole})) (chordal k u) := by
    intro u hu χ hχ
    have h1 : AEMeasurable (fun c : Curve => c.map χ) (chordal k u) :=
      N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hχ (N11_3Fin.ae_trace_half hko hu)
    exact ⟨h1, hthr.comp_aemeasurable h1⟩
  have hone : ∀ (u : Word), u.ready → ∀ χ : SphereMap, ContinuousOn χ (closure half) →
      (inChart χ (chordal k u)).map (fun c => c.through (E ∪ {pole}))
        = (chordal k u).map (fun c => (c.map χ).through (E ∪ {pole})) := fun u hu χ hχ =>
    AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable (hmap u hu χ hχ).1
  rw [hone w hw ψ hψ, hone v hv ψ' hψ'c]
  have hFw := (hmap w hw ψ hψ).2
  have hFv := (hmap v hv ψ' hψ'c).2
  rw [← hlw] at hFw ⊢
  rw [← hlv] at hFv ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hFw hmw.aemeasurable]
  rw [← N15_8Fin.turned_law h] at hFv ⊢
  have h1 : AEMeasurable (graphPath k v) ((w.field k).map (through 1 1 (chi k))) := hmv.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable h1 hT] at hFv ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hFv (h1.comp_aemeasurable hT)]
  refine Measure.map_congr ?_
  have he : ∀ᵐ g ∂w.field k, (graphPath k w g).Simple ∧ ψ ((graphPath k w g).run 1) ∈ E := by
    have := hend
    rw [← hlw] at this
    exact ae_of_ae_map hmw.aemeasurable this
  have hd : ∀ᵐ g ∂w.field k, (graphPath k v (through 1 1 (chi k) g)).Simple := by
    have := N5_2.ae_chordal_simple_ready hk hv
    rw [← hlv, ← N15_8Fin.turned_law h] at this
    exact ae_of_ae_map hT (ae_of_ae_map h1 this)
  filter_upwards [he, hd, target_steps hk0 (local41 hk0) hw hv h] with g hg hg' hs
  exact follow (e := graphPath k w g) (d := graphPath k v (through 1 1 (chi k) g)) hψ hψi hψp hE h0 hfar
    hfarp hψ'c hψ'i hψ'p hψ' hs.1.1 hs.2.1.1 hs.1.2 hs.2.1.2 hg.2 hg.1 hg' hs.2.2

end IGBlueprint.QWord
