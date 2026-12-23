import IGBlueprint.Lib.N72_3FinDen

/-!
# Node 72.0: the lift of a comparison with its banks

`lift_full`: the proof of `N72_3Fin.lift_band` with one more conclusion: under the cover the walks of the lifted band are the walks of the chord under the chart.
`disks_match`: so the disks of the lifted band and of the chord have the same images.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Lat

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (roundIn_pole Emb trace_closed rim_trace pre_of_ordered pole_cdisc)
open IGBlueprint.Lib.N60_4Fin (exists_up cover_fill map_comp map_self map_congr ordered_homeo)
open IGBlueprint.Lib.N72_2Fin (I_mem)
open IGBlueprint.Lib.N72_3Fin (band_half chart_homeo ng ng_pt ng_pole ng_ng ng_disc cone_ng)

variable {f : SphereMap} {e : ℝ}

/-- **A band seen through a chart of the disc lifts to the cover, with its walks.** -/
theorem lift_full {K : ℝ} {Z : BankPair} {X A : Curve} (hf : ChordChart f disc (pt 1) (cpt e)) (he : e ∈ Ioo (0 : ℝ) fullTurn)
    (hZ : Z.ordered X) (hX : X.trace ⊆ closure half) (hb : (Z.projected (roundIn Complex.I)).bandLaw K (X.map (roundIn Complex.I)))
    (hA : X.map f = A) (hA0 : A.start = pt 1) (h0 : pt 0 ∉ planarFill A.trace) :
    ∃ (Y : Curve) (W : BankPair), Y.start = pole ∧ Y.trace ⊆ closure half ∧ pt 0 ∉ Y.trace ∧ Y.map coneProjection = A ∧ W.encloses Y ∧
      pt 0 ∉ W.closed ∧ InjOn coneProjection W.closed ∧ ∀ s, (W s).map coneProjection = (Z s).map f := by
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
    rw [hA0, ng_pt, N72_3Fin.arg_I, N72_3Fin.cis_pi]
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
  · have hsB : (B s).trace ⊆ B.closed := fun x hx => Or.inr (by cases s; exacts [Or.inl hx, Or.inr hx])
    have hsZ : (Z s).trace ⊆ closure half := fun x hx => hc (Or.inr (by cases s; exacts [Or.inl hx, Or.inr hx]))
    have h1 : ContinuousOn (ng ∘ coverDisk Complex.I) (g '' (B s).trace) := ng.continuous.comp_continuousOn (G.cov hsB)
    show ((B s).map g).map coneProjection = _
    rw [hcc, map_comp (G.cont.mono hsB) h1, show B s = (Z s).map m from rfl]
    have h2 : ContinuousOn ((ng ∘ coverDisk Complex.I) ∘ g) (m '' (Z s).trace) := by
      rw [← N72_2Fin.traceH]; exact h1.comp (G.cont.mono hsB) (mapsTo_image _ _)
    rw [map_comp m.continuous.continuousOn h2]
    refine map_congr fun x hx => ?_
    show ng (coverDisk Complex.I (g (m x))) = f x
    rw [G.back _ (hsB (by rw [show B s = (Z s).map m from rfl, N72_2Fin.traceH]; exact ⟨x, hx, rfl⟩)), hmf x (hsZ hx), ng_ng]

/-- **The disks of the lift and of the chord.** -/
theorem disks_match {Z W : BankPair} {X Y : Curve} (hf : ChordChart f disc (pt 1) (cpt e)) (he : e ∈ Ioo (0 : ℝ) fullTurn)
    (hZ : Z.ordered X) (hc : Z.closed ⊆ closure half) (hd : ∀ C ∈ Z.disks, C.U ⊆ half) (hW : W.encloses Y)
    (h0 : pt 0 ∉ W.closed) (hi : InjOn coneProjection W.closed)
    (hm : ∀ s, (W s).map coneProjection = (Z s).map f) :
    (fun C : Chamber => C.image coneProjection) '' W.disks = (fun C : Chamber => C.image f) '' Z.disks := by
  have hd1 : ∀ C ∈ W.disks, C.U ⊆ half := hW.2.2.2
  have e1 : Emb coneProjection W W.disks := by
    refine ⟨fun x hx => ?_, hi, fun C hC h => ?_, fun C hC z hz => ?_⟩
    · have hx0 : x ≠ pt 0 := fun h => h0 (h ▸ hx)
      rw [N72_3Fin.cone_eq]
      exact (N60_4Fin.cover_cont _ hx0).continuousWithinAt
    · obtain ⟨z, -, e⟩ := hd1 C hC h; exact OnePoint.coe_ne_infty z e
    · have hi' : (0 : ℝ) < z.im := N17_2Chart.mem_half.1 (hd1 C hC hz)
      have hz0 : z ≠ 0 := fun h => by rw [h] at hi'; simp at hi'
      have key : ∀ v : ℂ, v ≠ 0 → coneProjection (pt v) = pt (cis (2 * (1 : ℂ).arg) * Complex.exp (coverTurn v)) := fun v hv => by
        rw [N72_3Fin.cone_eq]; unfold coverDisk
        rw [ite_eq_right (show pt v ≠ pt 0 from fun h => hv (OnePoint.coe_injective h))]; rfl
      refine ⟨by rw [key z hz0]; exact OnePoint.coe_ne_infty _, ?_⟩
      have h2 : DifferentiableAt ℂ (fun v : ℂ => cis (2 * (1 : ℂ).arg) * Complex.exp (coverTurn v)) z := by
        unfold coverTurn
        fun_prop (disch := exact hz0)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with v hv
      show value (coneProjection (pt v)) = _
      rw [key v hv]; rfl
  have hfm : MapsTo f (closure half) (closure disc) := (hf.1.1.2.2.1.mapsTo).closure_of_continuousOn hf.1.2
  obtain ⟨k, hk⟩ := chart_homeo hf he
  have e2 : Emb f Z Z.disks := by
    refine ⟨hf.1.2.mono hc, fun x hx y hy h => k.injective (by rw [← hk (hc hx), ← hk (hc hy), h]), fun C hC h => ?_, fun C hC z hz => ?_⟩
    · obtain ⟨z, -, e⟩ := hd C hC h; exact OnePoint.coe_ne_infty z e
    · have hz1 := hd C hC hz
      have h1 : f (pt z) ≠ pole := fun e => pole_cdisc (e ▸ hfm (subset_closure hz1))
      exact ⟨h1, hf.1.1.2.2.2.2 z hz1 h1⟩
  have h1 := N47_2Fin.disks_eq (N47_2Fin.pre_map (pre_of_ordered hW.1) e1)
  have h2 := N47_2Fin.disks_eq (N47_2Fin.pre_map (pre_of_ordered hZ) e2)
  rw [← h1, ← h2, show W.projected coneProjection = Z.projected f from funext hm]

end IGBlueprint.Lib.N72_0Fin.Lat
