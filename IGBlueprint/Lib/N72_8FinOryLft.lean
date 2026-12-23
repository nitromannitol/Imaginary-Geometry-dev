import IGBlueprint.Lib.N72_3FinDen
import IGBlueprint.Lib.N72_5FinCht
import IGBlueprint.Lib.N72_6FinFibTrn
import IGBlueprint.Lib.N72_8FinRayDefs

/-!
# Node 72.8, `OldRay`: the lifted band, seen from the frame

`arc_turn`: along a lifted arc the turn of the cover is the argument of the frame. `lift_band'`: the band of `N72_3Fin.lift_band`, with its sides seen in the frame.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ory

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N47_2Fin (strip_roundIn roundIn_pole roundIn_zero Emb disk_closed closed_map walk_closed trace_closed rim_trace pre_of_ordered
  mem_chalf mem_cdisc pole_cdisc)
open IGBlueprint.Lib.N60_4Fin (exists_up Up cover_fill map_comp map_self map_congr ordered_homeo open_half open_disc closed_facts)
open IGBlueprint.Lib.N72_2Fin (I_mem)
open IGBlueprint.Lib.N72_5Fin (cv cone_cv)

variable {f : SphereMap} {e : ℝ}

/-- The logarithm of the cover. -/
def lg (q : Sph) : ℂ := Complex.I * value (exchange q)

theorem exch_ne {q : Sph} (h : q ≠ pt 0) : exchange q ≠ pole := fun e => h (by
  rw [← N3_2.exchange_exchange q, e, ← N59_2Fin.exchange_zero, N3_2.exchange_exchange])

theorem cv_lg {q : Sph} (h : q ≠ pt 0) : cv (lg q) = q := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (exch_ne h)
  have hw' : exchange q = pt w := hw.symm
  unfold cv lg
  rw [hw', show value (pt w) = w from rfl, show -Complex.I * (Complex.I * w) = w by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul], ← hw',
    N3_2.exchange_exchange]

theorem lg_re {q : Sph} (h : q ∈ closure half) (h0 : q ≠ pt 0) : (lg q).re ≤ 0 := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (exch_ne h0)
  have h1 := N17_2Raw.mapsTo_exchange h
  rw [show exchange q = pt w from hw.symm] at h1
  have h2 : 0 ≤ w.im := mem_chalf.1 h1
  unfold lg
  rw [show exchange q = pt w from hw.symm, show value (pt w) = w from rfl]
  simpa using h2

theorem lg_pt {P : ℂ} (hP : P ∈ H) : lg (pt P) = coverTurn P := by
  unfold lg coverTurn
  rw [N72_6Fin.Fib.exch_pt hP, show value (pt (-P⁻¹)) = -P⁻¹ from rfl]
  ring

theorem lg_cont {q : Sph} (h : q ≠ pt 0) : ContinuousAt lg q := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (exch_ne h)
  have h1 : ContinuousAt value (exchange q) := by
    rw [← hw]
    exact (OnePoint.continuousAt_coe.2 continuousAt_id)
  exact continuousAt_const.mul (h1.comp N17_2Rev.continuous_exchange.continuousAt)

theorem arg_lg (v : ℂ) : ArgOf v.im (Complex.exp v) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- **The turn along a lifted arc.** -/
theorem arc_turn {O : Set Sph} {ω : ℂ → ℝ} (hω : ContinuousOn ω {v | pt v ∈ O ∧ ‖v‖ ≤ 1}) (hA : ∀ v, pt v ∈ O → ‖v‖ ≤ 1 → ArgOf (ω v) v) (h1 : ω 1 = 0) {Y : Curve}
    (hY : Y.start = pole) (hs : Y.trace ⊆ closure half) (h0 : pt 0 ∉ Y.trace) (hO : ∀ q ∈ Y.trace, coneProjection q ∈ O) {P : ℂ} (hP : P ∈ H) (hPY : pt P ∈ Y.trace) :
    (coverTurn P).im = ω (localCoord coneProjection P) := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, Y.run t ∈ Y.trace := fun t ht => ⟨t, ht, rfl⟩
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, Y.run t ≠ pt 0 := fun t ht h => h0 (h ▸ hm t ht)
  have hcl : ∀ q ∈ Y.trace, coneProjection q = pt (Complex.exp (lg q)) := fun q hq => by
    rw [← cone_cv, cv_lg fun h => h0 (h ▸ hq)]
  have c1 : ContinuousOn (fun t => lg (Y.run t)) (Icc 0 1) := fun t ht =>
    ((lg_cont (hn t ht)).comp (N17_2Window.continuous_run Y).continuousAt).continuousWithinAt
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (lg (Y.run t)) ∈ {v | pt v ∈ O ∧ ‖v‖ ≤ 1} := fun t ht => by
    refine ⟨by rw [← hcl _ (hm t ht)]; exact hO _ (hm t ht), ?_⟩
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    exact lg_re (hs (hm t ht)) (hn t ht)
  have c2 : ContinuousOn (fun t => ω (Complex.exp (lg (Y.run t)))) (Icc 0 1) := hω.comp (Complex.continuous_exp.comp_continuousOn c1) hmap
  have hz : lg (Y.run 0) = 0 := by
    rw [show Y.run 0 = pole from hY]
    unfold lg
    rw [← N59_2Fin.exchange_zero, N3_2.exchange_exchange]
    exact mul_zero _
  obtain ⟨t, ht, e1⟩ := hPY
  have h2 := N27_1Fin.lift_unique (X := ℝ) (S := Icc (0 : ℝ) 1) (a := fun t => (lg (Y.run t)).im) (b := fun t => ω (Complex.exp (lg (Y.run t)))) isPreconnected_Icc
    (Complex.continuous_im.comp_continuousOn c1) c2 (w := fun t => Complex.exp (lg (Y.run t))) (fun t _ => arg_lg _) (fun t ht => hA _ (hmap t ht).1 (hmap t ht).2)
    (x₀ := 0) ⟨le_rfl, zero_le_one⟩ (by simp only [hz, Complex.exp_zero, h1, Complex.zero_im]) t ht
  simp only [e1] at h2
  rw [← lg_pt hP, h2]
  congr 1
  show _ = value (coneProjection (pt P))
  rw [hcl _ (by rw [← e1]; exact hm t ht)]; rfl

/-- **A band seen through a chart of the disc lifts to the cover, and its sides are seen in the frame.** (ADAPTED COPY of `N72_3Fin.lift_band`, with the last clause.) -/
theorem lift_band' {K : ℝ} {Z : BankPair} {X A : Curve} (hf : ChordChart f disc (pt 1) (cpt e)) (he : e ∈ Ioo (0 : ℝ) fullTurn)
    (hZ : Z.ordered X) (hX : X.trace ⊆ closure half) (hb : (Z.projected (roundIn Complex.I)).bandLaw K (X.map (roundIn Complex.I)))
    (hA : X.map f = A) (hA0 : A.start = pt 1) (h0 : pt 0 ∉ planarFill A.trace) :
    ∃ (Y : Curve) (W : BankPair), Y.start = pole ∧ Y.trace ⊆ closure half ∧ pt 0 ∉ Y.trace ∧ Y.map coneProjection = A ∧ W.encloses Y ∧
      pt 0 ∉ W.closed ∧ InjOn coneProjection W.closed ∧
      ∀ s, ∃ σ, N47_2Fin.Seen (W s) ((Z s).map exchange) (fun q => exchange (InverseOn f (closure half) (coneProjection q))) σ := by
  obtain ⟨hc, hd, h8⟩ := band_half hZ hX hb
  obtain ⟨k, hk⟩ := chart_homeo hf he
  have hfm : MapsTo f (closure half) (closure disc) := (hf.1.1.2.2.1.mapsTo).closure_of_continuousOn hf.1.2
  set m : Sph ≃ₜ Sph := k.trans ng with hm
  have hmf : ∀ x ∈ closure half, m x = ng (f x) := fun x hx => by rw [hk hx]; rfl
  have hE : Emb m Z Z.disks := by
    refine ⟨m.continuous.continuousOn, m.injective.injOn, fun C hC hp => ?_, fun C hC z hz => ?_⟩
    · obtain ⟨z, -, e⟩ := hd C hC hp; exact OnePoint.coe_ne_infty z e
    · have hz1 := hd C hC hz
      have h1 : f (pt z) ≠ pole := fun e => pole_cdisc (e ▸ hfm (subset_closure hz1))
      have h2 := hf.1.1.2.2.2.2 z hz1 h1
      refine ⟨fun e => h1 ?_, h2.neg.congr_of_eventuallyEq ?_⟩
      · rw [hmf _ (subset_closure hz1)] at e; exact ng.injective (e.trans ng_pole.symm)
      · filter_upwards [N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz1)] with v hv
        have hv1 : pt v ∈ half := ⟨v, hv, rfl⟩
        have h3 : f (pt v) ≠ pole := fun e => pole_cdisc (e ▸ hfm (subset_closure hv1))
        show value (m (pt v)) = -value (f (pt v))
        rw [hmf _ (subset_closure hv1)]
        obtain ⟨w, hw⟩ : ∃ w, f (pt v) = pt w := (OnePoint.ne_infty_iff_exists.1 h3).imp fun _ h => h.symm
        rw [hw, ng_pt]; rfl
  have hsub : m '' Z.closed ⊆ closure disc := by
    rintro _ ⟨x, hx, rfl⟩; rw [hmf x (hc hx)]; exact ng_disc (hfm (hc hx))
  obtain ⟨hB, -⟩ := N72_2Fin.band_map m hZ hE hsub h8
  have hXm : X.map m = A.map ng := by
    rw [← hA, map_comp (hf.1.2.mono hX) ng.continuous.continuousOn]
    exact map_congr fun x hx => hmf x (hX hx)
  rw [hXm] at hB
  set B := Z.projected m with hBdef
  have hs : (A.map ng).start = pt (cis (2 * Complex.I.arg)) := by
    refine ((N7_4Fin.map_facts' ng.continuous.continuousOn).1).trans ?_
    show ng A.start = _
    rw [hA0, ng_pt, arg_I, cis_pi]
  have hB0 : pt 0 ∉ B.closed := by
    rw [hB.2.1, N72_2Fin.traceH, N72_2Fin.fillH ng ng_pole]
    rintro ⟨x, hx, e⟩
    have : x = pt 0 := by rw [← ng_ng x, e, ng_pt, neg_zero]
    exact h0 (this ▸ hx)
  obtain ⟨g, G⟩ := exists_up I_mem hB hs hB0
  have hAB := trace_closed (pre_of_ordered hB.1)
  have hYt : ((A.map ng).map g).trace = g '' (A.map ng).trace := (N7_4Fin.map_facts' (G.cont.mono hAB)).2.2
  have hWc : (B.projected g).closed ⊆ closure half := by rw [G.closed]; rintro _ ⟨z, hz, rfl⟩; exact G.half z hz
  have hcc : (coneProjection : SphereMap) = ng ∘ coverDisk Complex.I := funext cone_ng
  refine ⟨(A.map ng).map g, B.projected g, ?_, ?_, ?_, ?_, ⟨G.ord, cover_fill G.ord hWc, hWc, G.disks⟩, ?_, ?_, fun s => ?_⟩
  · exact ((N7_4Fin.map_facts' (G.cont.mono hAB)).1).trans G.root
  · rw [hYt]; rintro _ ⟨z, hz, rfl⟩; exact G.half z (hAB hz)
  · rw [hYt]; rintro ⟨z, hz, e⟩; exact G.ne z (hAB hz) e
  · have h1 : ContinuousOn (ng ∘ coverDisk Complex.I) (g '' (A.map ng).trace) := ng.continuous.comp_continuousOn (G.cov hAB)
    rw [hcc, map_comp (G.cont.mono hAB) h1, map_comp ng.continuous.continuousOn]
    · refine map_self fun x hx => ?_
      show ng (coverDisk Complex.I (g (ng x))) = x
      rw [G.back _ (hAB (by rw [N72_2Fin.traceH]; exact ⟨x, hx, rfl⟩)), ng_ng]
    · rw [← N72_2Fin.traceH]; exact h1.comp (G.cont.mono hAB) (mapsTo_image _ _)
  · rw [G.closed]; rintro ⟨z, hz, e⟩; exact G.ne z hz e
  · rw [G.closed]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [cone_ng, cone_ng] at e
    have := ng.injective e
    rw [G.back x hx, G.back y hy] at this
    rw [this]
  · set Ψ : SphereMap := fun q => exchange (InverseOn f (closure half) (coneProjection q)) with hΨ
    have hZt : (Z s).trace ⊆ closure half := fun x hx => hX (rim_trace (pre_of_ordered hZ) (by cases s; exacts [Or.inl hx, Or.inr hx]))
    have hBt : (B s).trace ⊆ B.closed := fun x hx => hAB (rim_trace (pre_of_ordered hB.1) (by cases s; exacts [Or.inl hx, Or.inr hx]))
    have hgc : ContinuousOn g (B s).trace := G.cont.mono hBt
    have hWt : (B.projected g s).trace = g '' (B s).trace := (N7_4Fin.map_facts' hgc).2.2
    have hBZ : (B s).trace = m '' (Z s).trace := N72_2Fin.traceH m _
    have hmm : ∀ x ∈ closure half, ng (m x) = f x := fun x hx => by rw [hmf x hx, ng_ng]
    have hcg : ∀ y ∈ (B s).trace, coneProjection (g y) = ng y := fun y hy => by rw [cone_ng, G.back y (hBt hy)]
    have hinv : ∀ x ∈ closure half, InverseOn f (closure half) (f x) = x := fun x hx => N6_4Fin.inverseOn_eq (fun a ha b hb h => k.injective (by rw [← hk ha, ← hk hb, h])) hx
    have hform : ∀ x ∈ (Z s).trace, coneProjection (g (m x)) = f x := fun x hx => by
      rw [hcg _ (hBZ ▸ mem_image_of_mem _ hx), hmm x (hZt hx)]
    have hW' : (B.projected g s).trace = (fun x => g (m x)) '' (Z s).trace := by rw [hWt, hBZ, image_image]
    have hcc' : ContinuousOn coneProjection (B.projected g s).trace := by
      rw [hWt, hcc]
      exact ng.continuous.comp_continuousOn (G.cov hBt)
    have hΨe : EqOn Ψ (exchange ∘ k.symm ∘ coneProjection) (B.projected g s).trace := by
      rw [hW']
      rintro _ ⟨x, hx, rfl⟩
      show exchange (InverseOn f (closure half) (coneProjection (g (m x)))) = exchange (k.symm (coneProjection (g (m x))))
      rw [hform x hx, hinv x (hZt hx), hk (hZt hx), k.symm_apply_apply]
    have hΨc : ContinuousOn Ψ (B.projected g s).trace :=
      (N17_2Rev.continuous_exchange.comp_continuousOn (k.symm.continuous.comp_continuousOn hcc')).congr hΨe
    have hgm : ContinuousOn (fun x => g (m x)) (Z s).trace := hgc.comp m.continuous.continuousOn fun x hx => hBZ ▸ mem_image_of_mem _ hx
    have hΨg : ∀ x ∈ (Z s).trace, Ψ (g (m x)) = exchange x := fun x hx => by
      show exchange (InverseOn f (closure half) (coneProjection (g (m x)))) = _
      rw [hform x hx, hinv x (hZt hx)]
    have hΨi : InjOn Ψ (B.projected g s).trace := by
      rw [hW']
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      simp only [hΨg x hx, hΨg y hy] at h
      rw [N7_1C.exchange_injective h]
    obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen hΨc hΨi
    refine ⟨σ, ?_⟩
    have e1 : (B.projected g s).map Ψ = (Z s).map exchange := by
      have e2 : B.projected g s = (Z s).map (fun x => g (m x)) := by
        show ((Z s).map m).map g = _
        rw [map_comp m.continuous.continuousOn (by rw [← hBZ]; exact hgc)]; rfl
      rw [e2, map_comp hgm (by rw [← hW']; exact hΨc)]
      exact map_congr fun x hx => hΨg x hx
    rwa [e1] at hσ

end IGBlueprint.Lib.N72_8Fin.Ory
