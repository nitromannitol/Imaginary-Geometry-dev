import IGBlueprint.Lib.N44_2FinSid
import IGBlueprint.Lib.N43_3FinJoi

/-!
# Node 44.2, step `EdgeStep`: the lift of the second stage

`stage_lift`: the second stage of an arm, lifted to the slit chart of its first arc, starts at the west access `0` of the landing point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_5Fin
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N43_3Fin.Cho IGBlueprint.Lib.N43_3Fin.Joi

variable {a : ArmInput}

theorem plnC_of_pln {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ} (P : Pln a Φ τ op sd ot) : PlnC a.first a.z a.x Φ τ op sd ot :=
  ⟨P.conf, P.cont, P.inf, P.near, P.bdd, P.lift, P.zero, P.opn, P.sdp, P.otp, P.atO, P.at0, P.atS, P.atT, P.realL, P.realR, P.ltL, P.ltR,
    P.top, P.bot, P.mid, P.injL, P.injR, P.injO⟩

theorem arcC_of_arc (h : Arc a) : ArcC a.first a.z a.x := ⟨h.seed, h.start, h.finish, h.simple, h.inside, h.pos⟩

/-- **The lift of the second stage.** -/
theorem stage_lift (h : Arc a) (hl : a.slit.valid a) {t : ℝ≥0} {S : Finset ℝ}
    (hR : Reaches (a.slit.stage a) (a.slit.M a.slit.other) a.slit.q S t) :
    ∃ Φ τ op sd ot, PlnC a.first a.z a.x Φ τ op sd ot ∧ ∃ (T : Set ℂ) (s p : ℝ), IsCompact T ∧ IsPreconnected T ∧ T ⊆ Hbar ∧ (0 : ℂ) ∈ T ∧
      (s : ℂ) ∈ T ∧ Φ s = p ∧ (a.slit.tail a).finish = realPt p ∧ p < 0 ∧ ∀ v ∈ T, pt (Φ v) ∈ (a.slit.tail a).trace := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  refine ⟨Φ, τ, _, _, _, plnC_of_pln P, ?_⟩
  set l := a.slit with hldef
  set y := l.stage a with hy
  have hhit : l.hit a = t := hR.least.csInf_eq
  have ht := hR.pos
  have hV : ∀ s ∈ Icc 0 t, Val a l Φ t s (y.η s) := fun s hs => val P h hR hs
  have h0 : ∀ s : ℝ≥0, s = 0 → y.η s = 0 := fun s e => by rw [e]; exact hR.zero
  have hm : ∀ s ∈ Icc 0 t, y.η s ∈ Hbar ∧ y.η s ≠ l.q := fun s hs => (hV s hs).mem P (h0 s)
  have hch : ∀ s ∈ Icc 0 t, l.chart (pt (y.η s)) = pt (Φ (preC l (y.η s))) := fun s hs =>
    chart_pt hf (hm s hs).1 (hm s hs).2
  obtain ⟨c1, c2, c3, c4⟩ := path_facts hR.cont ht hR.inj
  have h0t : (0 : ℝ≥0) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have htt : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  set K : Set Sph := (fun s => pt (y.η s)) '' Icc 0 t with hK
  have hKc : IsCompact K := isCompact_Icc.image (OnePoint.continuous_coe.comp hR.cont)
  have hpc : ContinuousOn (preC l) {z | z ∈ Hbar ∧ z ≠ l.q} :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).inv₀ fun z hz => sub_ne_zero.2 (Ne.symm hz.2))
  have hcont : ContinuousOn l.chart K := by
    have h1 : ContinuousOn (fun z : ℂ => pt (Φ (preC l z))) {z | z ∈ Hbar ∧ z ≠ l.q} :=
      OnePoint.continuous_coe.comp_continuousOn (P.cont.comp hpc fun z hz => preC_Hbar hz.1)
    rintro _ ⟨s, hs, rfl⟩
    have h2 : ContinuousOn (fun p : Sph => pt (Φ (preC l (value p)))) (pt '' {z | z ∈ Hbar ∧ z ≠ l.q}) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ContinuousWithinAt.comp (g := fun z : ℂ => pt (Φ (preC l z))) (t := {z | z ∈ Hbar ∧ z ≠ l.q}) (h1 z hz)
        (N59_2Fin.continuousAt_value' (OnePoint.coe_ne_infty z)).continuousWithinAt ?_
      rintro _ ⟨w, hw, rfl⟩; exact hw
    have h3 : K ⊆ pt '' {z | z ∈ Hbar ∧ z ≠ l.q} := by rintro _ ⟨u, hu, rfl⟩; exact ⟨_, hm u hu, rfl⟩
    refine ((h2.mono h3).congr ?_) _ ⟨s, hs, rfl⟩
    rintro _ ⟨u, hu, rfl⟩; exact hch u hu
  have htail : l.tail a = (RootData.stopped y t).path.map l.chart := by
    show (RootData.stopped (l.stage a) (l.hit a)).path.map l.chart = _
    rw [hhit]
  obtain ⟨m1, m2, m3⟩ := N59_2Fin.map_facts' hKc c4.subset hcont
  rw [← htail] at m1 m2 m3
  have htr : (l.tail a).trace = (fun s => pt (Φ (preC l (y.η s)))) '' Icc 0 t := by
    rw [m3, c4, image_image]; exact image_congr hch
  obtain ⟨X, r, -, hX, hXq, hr1, -, -, -, -, hrt⟩ : ∃ X r : ℝ, 0 < t ∧ y.η t = X ∧ X ≠ l.q ∧ Φ (preC l (y.η t)) = r ∧
      (pre l X < 0 ∨ l.other < pre l X) ∧ r ≠ a.x ∧ r ≠ 0 ∧ (t < t → 0 < r) ∧ (t = t → r < 0) := by
    rcases hV t htt with ⟨h1, -⟩ | ⟨-, h1, -⟩ | h1
    exacts [absurd h1 ht.ne', absurd h1 (lt_irrefl _), h1]
  have hfin : (l.tail a).finish = realPt r := by rw [m2, c3, hch t htt, hr1]; rfl
  have hc : ContinuousOn (fun s => preC l (y.η s)) (Icc 0 t) := hpc.comp hR.cont.continuousOn fun s hs => hm s hs
  refine ⟨(fun s => preC l (y.η s)) '' Icc 0 t, pre l X, r, isCompact_Icc.image_of_continuousOn hc, isPreconnected_Icc.image _ hc, ?_, ?_, ?_, ?_, hfin, hrt rfl, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact preC_Hbar (hm s hs).1
  · refine ⟨0, h0t, ?_⟩
    show preC l (y.η 0) = 0
    have e : pre l 0 = 0 := by unfold pre ArmSlit.q; rw [sub_zero, ← inv_neg, inv_inv]; ring
    rw [hR.zero, ← Complex.ofReal_zero, preC_real, e]
  · exact ⟨t, htt, by show preC l (y.η t) = _; rw [hX, preC_real]⟩
  · rw [← hr1, hX, preC_real]
  · rintro _ ⟨s, hs, rfl⟩
    rw [htr]; exact ⟨s, hs, rfl⟩

end IGBlueprint.Lib.N44_2Fin
