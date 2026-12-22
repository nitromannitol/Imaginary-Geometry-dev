import IGBlueprint.Lib.N10_8FinWay
import IGBlueprint.Lib.N73_1FinPath

/-!
# Node 10.8: free routes at horizontal crosscuts

`route_ae`: if a chart is high at a crosscut and at one of the two rays beyond the crosscut, then almost every
chord of a legal word has a free high route after its first visit of the crosscut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical unitInterval

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid)

variable {k : ℝ} {w : Word}

/-- **A free route from a way in the plane.** -/
theorem route_of_way {a : Stage} (h : Full w a) {T : ℝ≥0} (hT : 0 < T) (him : 0 < (a.η T).im)
    {Φ : SphereMap} {ℓ : ℝ} (hq : high ℓ (Φ (pt (a.η T)))) (hpole : high ℓ (Φ pole))
    (hw : Op {p | p ∈ half ∧ p ∉ (a.segment T).trace ∧ high ℓ (Φ p)} (pt (a.η T)) pole) :
    FreeRoute Φ (a.segment T) {z | high ℓ z} := by
  obtain ⟨U, hU, hZ⟩ := zipChart_chord (Gd.cont h.gd) h.facts.zero h.facts.gen h.life hT
  have hG := Gd.gst h.gd
  obtain ⟨hz, hz0, hzp, hzp', -, hzt⟩ := zp_stage hG hT (h.lt T)
  have hxp : pole ∉ (a.segment T).trace := fun hp => by
    obtain ⟨s, -, e⟩ := (mem_seg h.facts.gen).1 hp
    exact OnePoint.coe_ne_infty _ e
  obtain ⟨p, hp⟩ := hw
  set ω : ℝ → Sph := fun t => p.extend t with hω
  have hωc : Continuous ω := p.extend.continuous
  have hωe : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1), ω t = p ⟨t, ht⟩ := fun ht => p.extend_apply ht
  have hωP : ∀ t ∈ Ioo (0 : ℝ) 1, ω t ∈ {p | p ∈ half ∧ p ∉ (a.segment T).trace ∧ high ℓ (Φ p)} :=
    fun t ht => by
      rw [hωe ⟨ht.1.le, ht.2.le⟩]
      exact hp _ (fun e => ht.1.ne' (congrArg Subtype.val e)) (fun e => ht.2.ne (congrArg Subtype.val e))
  have hω0 : ω 0 = pt (a.η T) := p.extend_zero
  have hω1 : ω 1 = pole := p.extend_one
  -- the way is in the component of the pole
  obtain ⟨R, hR, hRx⟩ := out_sub ((N37_3.isCompact_trace (a.segment T)).isClosed.isOpen_compl.mem_nhds hxp)
  have hout := comp_out hU (pole_closure hZ) hR hRx
  have hωU : ∀ t ∈ Ioo (0 : ℝ) 1, ω t ∈ U := by
    have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), ω t ∈ (lowC R)ᶜ ∧ t ∈ Ioo (0 : ℝ) 1 := by
      refine Filter.Eventually.and ?_ (Ioo_mem_nhdsLT zero_lt_one)
      refine (hωc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually ?_
      rw [hω1]; exact (isClosed_lowC R).isOpen_compl.mem_nhds (pole_lowC R)
    obtain ⟨t₀, h2, h3⟩ := h1.exists
    have h4 : ω t₀ ∈ U := by
      obtain ⟨⟨z, hz, e⟩, -⟩ := hωP t₀ h3
      rw [← e] at h2 ⊢
      exact hout z hz (not_le.1 fun hn => h2 (mem_lowC.2 hn))
    intro t ht
    obtain ⟨u, hu, rfl⟩ := hU
    rw [connectedComponentIn_eq h4]
    exact (isPreconnected_Ioo.image ω hωc.continuousOn).subset_connectedComponentIn ⟨t₀, h3, rfl⟩
      (by rintro _ ⟨v, hv, rfl⟩; exact ⟨(hωP v hv).1, (hωP v hv).2.1⟩) ⟨t, ht, rfl⟩
  obtain ⟨β, hβc, hβ, hβh⟩ := hz.lift one_pos hωc.continuousOn fun t ht => by
    rw [hZ.1.1.2.2.1.image_eq]; exact hωU t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hβ0 : β 0 = pt 0 := hzt (fun s hs e => hs.ne (h.inj e)) him _ (hβ 0 h0).1 (by rw [(hβ 0 h0).2, hω0])
  have hβ1 : β 1 = pole := hzp' _ (hβ 1 h1).1 (by rw [(hβ 1 h1).2, hω1])
  set d : RawCurve := ⟨fun t : I => β t, hβc.comp_continuous continuous_subtype_val fun t => t.2⟩ with hd
  have hd0 : d 0 = pt 0 := hβ0
  have hd1 : d 1 = pole := hβ1
  refine ⟨U, a.zipChart T, Curve.ofRaw d, hU, hZ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [N4_3Rep.start_ofRaw, hd0]
  · rw [N4_3Rep.finish_ofRaw, hd1]
  · rw [N4_1.trace_ofRaw]
    rintro _ ⟨t, rfl⟩
    exact (hβ t t.2).1
  · refine (N73_1Fin.openTrace_sub (p := d) (by rw [hd0, hd1]; exact OnePoint.coe_ne_infty _)).trans ?_
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact hβh t ⟨lt_of_le_of_ne t.2.1 fun e => ht0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => ht1 (Subtype.ext e)⟩
  · rw [N4_1.trace_ofRaw]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    show high ℓ (Φ (a.zipChart T (β t)))
    rw [(hβ t t.2).2]
    rcases t.2.1.eq_or_lt with e | h2
    · rw [← e, hω0]; exact hq
    rcases t.2.2.eq_or_lt with e | h3
    · rw [e, hω1]; exact hpole
    · exact (hωP t ⟨h2, h3⟩).2.2

/-- The part of a crosscut after an interior point, towards one side. -/
theorem Wc.part {γ : ℝ → Sph} {a : Side → ℝ} (h : Wc γ a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : Side)
    {P : Set Sph} (hP : ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ t → γ u ∈ P) : Op P (γ t) (realPt (s.sign * a s)) := by
  have key : ∀ e : ℝ, e ∈ Icc (0 : ℝ) 1 → (∀ u ∈ Ioo (0 : ℝ) 1, t + u * (e - t) ∈ Ioo (0 : ℝ) 1) →
      e ≠ t → Op P (γ t) (γ e) := by
    intro e he hu het
    have hm : ∀ u : I, t + (u : ℝ) * (e - t) ∈ Icc (0 : ℝ) 1 := fun u => by
      have h1 := u.2.1
      have h2 := u.2.2
      constructor
      · nlinarith [mul_nonneg h1 he.1, mul_nonneg (sub_nonneg.2 h2) ht.1.le]
      · nlinarith [mul_nonneg h1 (sub_nonneg.2 he.2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ht.2.le)]
    refine ⟨⟨⟨fun u => γ (t + u * (e - t)), h.cont.comp_continuous (by fun_prop) hm⟩, ?_, ?_⟩, ?_⟩
    · show γ (t + ((0 : I) : ℝ) * (e - t)) = _; simp
    · show γ (t + ((1 : I) : ℝ) * (e - t)) = _; simp
    · intro u h0 h1
      have hu' : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne u.2.1 fun e => h0 (Subtype.ext e.symm),
        lt_of_le_of_ne u.2.2 fun e => h1 (Subtype.ext e)⟩
      refine hP _ (hu u hu') fun e' => ?_
      have : (u : ℝ) * (e - t) = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · exact hu'.1.ne' h2
      · exact het (by linarith)
  cases s
  · have h1 := key 0 ⟨le_rfl, zero_le_one⟩ (fun u hu => ⟨by nlinarith [ht.1, hu.1, hu.2],
      by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩) ht.1.ne
    rw [h.zero] at h1
    simpa [Side.sign] using h1
  · have h1 := key 1 ⟨zero_le_one, le_rfl⟩ (fun u hu => ⟨by nlinarith [ht.1, ht.2, hu.1, hu.2],
      by nlinarith [ht.2, hu.1, hu.2, mul_pos (sub_pos.2 hu.2) (sub_pos.2 ht.2)]⟩) ht.2.ne'
    rw [h.one] at h1
    simpa [Side.sign] using h1

/-- Every complete path visits a crosscut. -/
theorem mem_ES {γ : ℝ → Sph} {b : Side → ℝ} (hγ : Wc γ b) {a : Stage} (h : Full w a)
    (h0 : a.path.start = pt 0) (hc : a.path.trace ⊆ closure half) : a ∈ ES (closedHit (tr γ)) := by
  have hf : a.path.finish = pole := StrongMarkov.path_finish' h.facts.gen h.life
  obtain ⟨t, ht, hm⟩ := hγ.hits (d := a.path.run) (N1_2.continuousOn_run _) h0 hf fun t ht => hc ⟨t, ht, rfl⟩
  obtain ⟨u, hu, e⟩ := N8_1Fin.mem_trace_path h.facts.gen (p := a.path.run t) ⟨t, ht, rfl⟩
    (fun e => hγ.ne_pole hm (by rw [← e, hf]))
  exact (of_hit (closedHit_valid hγ.closed) h.gd hu (not_disjoint_iff.2
    ⟨_, (mem_seg h.facts.gen).2 ⟨u, le_rfl, rfl⟩, by rw [e]; exact hm⟩)).1

/-- **Free routes at a crosscut with one high ray.** -/
theorem route_ae (hk : ordinary k) {r B : ℝ} (hr : -2 < r) (hB : 0 ≤ B) (hw : w.legal)
    (hin : ∀ s' z, 0 ≤ z → r ≤ w.cum s' z) (hb : ∀ s' z, 0 ≤ z → |w.cum s' z| ≤ B) {Φ : SphereMap} (hΦ : Zp Φ)
    {γ : ℝ → Sph} {b : Side → ℝ} (hγ : Wc γ b) {ℓ : ℝ} (hlev : ∀ p ∈ tr γ, high ℓ (Φ p))
    (hpole : high ℓ (Φ pole)) {s : Side}
    (hray : ∀ y, b s ≤ y → high ℓ (Φ (realPt (s.sign * y)))) :
    ∀ᵐ a ∂stageLaw k w, FreeRoute Φ (a.path.through (tr γ)) {z | high ℓ z} := by
  have hwr := N5_2.ready_of_legal hw
  have hS := closedHit_valid hγ.closed
  have hnr : ∀ s' : Side, ∀ᵐ a ∂stageLaw k w, realPt (s'.sign * b s') ∉ a.path.trace := fun s' =>
    ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1)
      (no_real hk hr hB (s := s') hwr hb (hγ.pos s') (fun z hz => hin s' z hz.1))
  have hgood := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) (N4_5I.C3a k w hk hwr hw)
  filter_upwards [ae_full hk hw, hnr .left, hnr .right, hgood] with a h hn1 hn2 hgd
  have ha : a ∈ ES (closedHit (tr γ)) := mem_ES hγ h hgd.2.1 hgd.2.2.2.1
  obtain ⟨hT0, hlt, hTm⟩ := hit_spec hγ.closed hγ.ne_zero ha
  obtain ⟨-, -, hseg, -⟩ := ES_spec hS ha
  have him : 0 < (a.η (Tm (closedHit (tr γ)) a)).im := im_pos_of h hγ (by rintro (_ | _); exacts [hn1, hn2]) hTm
  have hseg' : a.path.through (tr γ) = a.segment (Tm (closedHit (tr γ)) a) := hseg.symm
  rw [hseg']
  set T := Tm (closedHit (tr γ)) a with hT
  obtain ⟨t, ht, hte⟩ := id hTm
  have hti : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 fun e => hn1 ?_, lt_of_le_of_ne ht.2 fun e => hn2 ?_⟩
    · have h2 : pt (a.η T) ∈ a.path.trace := N4_5Q.mem_finiteTrace h.facts.gen T
      rw [← hte, ← e, hγ.zero] at h2
      simpa [Side.sign] using h2
    · have h2 : pt (a.η T) ∈ a.path.trace := N4_5Q.mem_finiteTrace h.facts.gen T
      rw [← hte, e, hγ.one] at h2
      simpa [Side.sign] using h2
  have hxp : pole ∉ (a.segment T).trace := fun hp => by
    obtain ⟨u, -, e⟩ := (mem_seg h.facts.gen).1 hp
    exact OnePoint.coe_ne_infty _ e
  refine route_of_way h hT0 him (hlev _ hTm) hpole ?_
  refine exists_way hΦ.cont hpole (N37_3.isCompact_trace _).isClosed hxp (s := s) (A := b s)
    (fun y hy => ⟨fun hn => ?_, hray y hy⟩) ?_
  · -- the ray beyond the crosscut is not visited
    obtain ⟨u, hu, e⟩ := (mem_seg h.facts.gen).1 hn
    have e' : a.η u = ((s.sign * y : ℝ) : ℂ) := pt_inj e
    obtain ⟨_, ⟨v, hv, rfl⟩, hvJ⟩ := hγ.meets (K := a.η '' Icc 0 u)
      (isPreconnected_Icc.image _ h.cont.continuousOn) (by rintro _ ⟨v, -, rfl⟩; exact h.im v)
      ⟨0, ⟨le_rfl, zero_le⟩, h.facts.gen.1.1⟩ hy ⟨u, ⟨zero_le, le_rfl⟩, e'⟩
    have h3 : T ≤ v := not_lt.1 fun h4 => hlt v h4 hvJ
    have h4 : u = T := le_antisymm hu (h3.trans hv.2)
    rw [← h4, e', Complex.ofReal_im] at him
    exact lt_irrefl _ him
  · rw [← hte]
    refine hγ.part hti s fun u hu hut => ⟨hγ.up u hu, fun hn => ?_, hlev _ ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩
    obtain ⟨v, hv, e⟩ := (mem_seg h.facts.gen).1 hn
    have h3 : v = T := by
      rcases hv.lt_or_eq with h4 | h4
      · exact absurd (e ▸ ⟨u, Ioo_subset_Icc_self hu, rfl⟩ : pt (a.η v) ∈ tr γ) (hlt v h4)
      · exact h4
    rw [h3, ← hte] at e
    exact hut (hγ.inj (Ioo_subset_Icc_self hu) ht e.symm)

end IGBlueprint.Lib.N10_8Fin
