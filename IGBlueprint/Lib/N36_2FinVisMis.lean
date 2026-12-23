import IGBlueprint.Lib.N36_2FinVisLns
import IGBlueprint.Lib.N36_2FinReaCht
import IGBlueprint.Lib.N36_2FinWidCod
import IGBlueprint.Lib.N36_2FinFie

/-!
# Node 36.2, step `VisitStep`: a ray in the disk at a mark misses a given point of the chart

`miss_at`: let `v` be a point of the half-plane and `x` its image in the disk at the mark `q j`. Almost surely the ray from the mark `q m`
does not hit `x` before it leaves a window inside the disk. The field of the disk is independent of the walls, and the point `x` is read
from the walls (`cell`); for fixed walls this is `polar_conf`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N34_5FinPrj
open IGBlueprint.Lib.N34_5FinDsk (fin_lawAt prob_plain)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- What is known on the disk at a mark. -/
structure Dsk (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) : Prop where
  valid : (len k u q L R j h).valid
  inj : InjOn (len k u q L R j h).project H
  codd : Codd (wal L R j h)

theorem codd_geo {Ls Rs : ℕ → Ray} {c : Contour} (G : Geo k q Ls Rs c) (j : ℕ) : Codd (wls (Ls j) (Rs j)) := by
  obtain ⟨e, e', W, -, h1, h2⟩ := G.world
  obtain ⟨a, ha⟩ := h1 j
  obtain ⟨b, hb⟩ := h2 j
  have nE := W.nL (q j) (mem_range_self j)
  have nE' := W.nR (q j) (mem_range_self j)
  rw [ha, hb, wls_eq nE a b]
  exact codd_ray nE nE'

theorem dsk_ae (B : Base k u q L R) (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) :
    ∀ᵐ h ∂lawAt k u q j, Dsk k u q L R j h := by
  filter_upwards [(law_ac j).ae_le hf, (law_ac j).ae_le B.geo, mem_act_ae B j] with h ⟨e, he⟩ G ha
  obtain ⟨d1, d2, d3, a, ha, d4⟩ := N34_5FinDsk.det_mark he j ha
  exact ⟨d1, (N34_5FinDsk.det_facts d1 d2 d3 ha d4 rfl).1, codd_geo G j⟩

theorem sec_congr (j : ℕ) (h : PlaneField) (w : Window × Window) (z : ℂ) (θ : ℝ) :
    cod k θ z w (restrictField w.2 (sec k L j h)) = cod k θ z w (restrictField w.2 h) :=
  (cod_congr (N29_12Fin.fc_restrict le_top ⟨(L j h).groundIndex, rfl⟩)).symm

/-- **One lens.** -/
theorem miss_lens (hk : flowing k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) {z₀ z x : ℂ} {w : Window × Window}
    (hw : Pair univ w) (hz : z ∈ points w.1) (hsub : closure (points w.2) ⊆ points (l.window z₀)) (hx : z ≠ x) (θ : ℝ) :
    ∀ᵐ T ∂(plainHeights (dual k)).law, ∀ s : PlaneField, T = l.unsigned k z₀ s → pt x ∉ (cod k θ z w (restrictField w.2 s)).trace := by
  obtain ⟨V, hV, C⟩ := lens_conf hv hi z₀
  have h1 := polar_conf hk C (plain_harm (dual k)) (w := w) ⟨hw.c1, hw.c2, hw.ins, hw.cpt, hV ▸ hsub⟩ hz hx θ
  exact h1.mono fun T hT s hs => hT s (hs.trans (uns_eq hk.1 hv hi s))

theorem point_chart {l : Lens} (hv : l.valid) (z : ℂ) {v : ℂ} (hv' : v ∈ H) : ∃ x, l.chartAt z (pt v) = pt x :=
  ⟨_, N34_5FinPrj.chartAt_pt hv z hv'⟩

/-- **A ray from a mark misses the image of a point of the half-plane.** -/
theorem miss_at (B : Base k u q L R) (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j m : ℕ) {w : Window × Window}
    (hw : Pair univ w) (hz : q m ∈ points w.1) (θ : ℝ) {v : ℂ} (hv : v ∈ H) :
    ∀ᵐ h ∂lawAt k u q j, closure (points w.2) ⊆ points (dsk k u q L R j h) →
      (len k u q L R j h).chartAt (q j) (pt v) ≠ pt (q m) →
      (len k u q L R j h).chartAt (q j) (pt v) ∉ (cod k θ (q m) w (restrictField w.2 h)).trace := by
  have hP := isProb_plaw (good B.flow)
  have := fin_lawAt B j
  have := prob_plain k
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hK := given_less (Fie.cell B j) (g := Prod.fst) measurable_fst
  have hZ : AEMeasurable (wal L R j) (lawAt k u q j) := hK.1
  have hT : AEMeasurable (Fie.rw' k u q L R j) (lawAt k u q j) := hK.2.1
  have hK' : (lawAt k u q j).map (fun h => (wal L R j h, Fie.rw' k u q L R j h)) =
      ((lawAt k u q j).map (wal L R j)).prod (plainHeights (dual k)).law := law_const hK
  -- the chart is read from the walls
  obtain ⟨⟨-, f, hf', hfe⟩, -, -⟩ := B.cells j u
  rw [← lawAt_eq B j] at hfe
  set E : Walls → Window := fun a => winW (q j) (f a).1 with hE
  set X : Walls → Sph := fun a => rdc (q j) (f a) (pt v) with hX
  have hEm : Measurable E := (meas_winW (q j)).comp hf'.fst
  have hXm : Measurable X := (meas_rdc (q j) (pt v)).comp hf'
  have hEe : ∀ᵐ h ∂lawAt k u q j, E (wal L R j h) = dsk k u q L R j h ∧ X (wal L R j h) = (len k u q L R j h).chartAt (q j) (pt v) := by
    filter_upwards [hfe] with h h1
    have h1' : f (wal L R j h) = (len k u q L R j h).chartCode := h1
    refine ⟨?_, ?_⟩
    · show winW (q j) (f (wal L R j h)).1 = _
      rw [h1']; rfl
    · show rdc (q j) (f (wal L R j h)) (pt v) = _
      rw [h1']; exact rdc_code _ _ (subset_closure (mem_image_of_mem pt hv))
  have hC : IsCompact (closure (points w.2)) := hw.cpt
  have hS : MeasurableSet {a : Walls | closure (points w.2) ⊆ points (E a)} := hEm (N4_7Inv.measurableSet_compact_sub hC)
  -- the curve is read from the walls and the field of the disk
  let c : PlaneField → Curve := fun h => if closure (points w.2) ⊆ points (E (wal L R j h)) then cod k θ (q m) w (restrictField w.2 h) else default
  have hcm : AEMeasurable c (lawAt k u q j) := by
    obtain ⟨Z, hZm, hZe⟩ := hZ
    refine ⟨fun h => if closure (points w.2) ⊆ points (E (Z h)) then cod k θ (q m) w (restrictField w.2 h) else default,
      Measurable.ite (hZm hS) ((meas_cod B.flow hw hz).comp (N25_2.measurable_restrictField le_top)) measurable_const, ?_⟩
    filter_upwards [hZe] with h h1
    simp only [c, h1]
  have hD := (dsk_ae B hf j).and hEe
  have hpair : AEMeasurable (fun h => (enc (wal L R j h), Fie.rw' k u q L R j h)) (lawAt k u q j) := (meas_enc.comp_aemeasurable hZ).prodMk hT
  -- the field on the window is read from the lens
  have field : ∀ h h', Dsk k u q L R j h → E (wal L R j h) = dsk k u q L R j h → closure (points w.2) ⊆ points (E (wal L R j h)) →
      wal L R j h = wal L R j h' → Fie.rw' k u q L R j h = Fie.rw' k u q L R j h' →
      restrictField w.2 (sec k L j h) = restrictField w.2 (sec k L j h') := by
    intro h h' d e hs e1 e2
    have hl : len k u q L R j h' = len k u q L R j h := by unfold len; rw [e1]
    unfold Fie.rw' at e2
    rw [hl, uns_eq B.flow.1 d.valid d.inj, uns_eq B.flow.1 d.valid d.inj] at e2
    obtain ⟨V, hV, C⟩ := lens_conf d.valid d.inj (q j)
    have h1 := N27_5KerMove.read_mv C (chi k) (O := hWin) (U := ⊤) subset_rfl le_top (h := sec k L j h) rfl
    have h2 := N27_5KerMove.read_mv C (chi k) (O := hWin) (U := ⊤) subset_rfl le_top (h := sec k L j h') rfl
    have hsub : w.2 ≤ imW (prj (len k u q L R j h) (q j)) hWin := by
      show points w.2 ⊆ points _
      rw [C.homeo.points_imW subset_rfl, C.bij.image_eq, hV]
      rw [e] at hs
      exact subset_closure.trans hs
    have h3 : restrictField (imW (prj (len k u q L R j h) (q j)) hWin) (sec k L j h) =
        restrictField (imW (prj (len k u q L R j h) (q j)) hWin) (sec k L j h') := h1.trans ((congrArg _ e2).trans h2.symm)
    rw [← N28_2Fin.restrict_restrict hsub le_top (sec k L j h), h3, N28_2Fin.restrict_restrict hsub le_top (sec k L j h')]
  obtain ⟨-, g, hg, hge⟩ : Recovers (lawAt k u q j) (fun h => (enc (wal L R j h), Fie.rw' k u q L R j h)) c := by
    refine N32_3Fin.recovers_std (std_at j) hpair hcm (D := {h | _}) hD ?_
    rintro h ⟨d, e, -⟩ h' ⟨d', e', -⟩ he
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    have e1 : wal L R j h = wal L R j h' := by rw [← dcd_enc d.codd, he1, dcd_enc d'.codd]
    show (if _ then _ else _) = if _ then _ else _
    rw [← e1]
    by_cases hs : closure (points w.2) ⊆ points (E (wal L R j h))
    · rw [ite_eq_left hs, ite_eq_left hs, ← sec_congr (L := L) j h, ← sec_congr (L := L) j h', field h h' d e hs e1 he2]
    · rw [ite_eq_right hs, ite_eq_right hs]
  -- the null set
  let N : Walls × HField → Prop := fun p => closure (points w.2) ⊆ points (E p.1) → X p.1 ≠ pt (q m) → X p.1 ∉ (g (enc p.1, p.2)).trace
  have hNm : MeasurableSet {p | N p} := by
    have hbs : BorelSpace Sph := PathMeasurable.sph_borel
    have m1 : MeasurableSet {p : Walls × HField | closure (points w.2) ⊆ points (E p.1)} := measurable_fst hS
    have m2 : MeasurableSet {p : Walls × HField | X p.1 = pt (q m)} := (hXm.comp measurable_fst) (measurableSet_singleton _)
    have m3 : MeasurableSet {p : Walls × HField | X p.1 ∈ (g (enc p.1, p.2)).trace} :=
      ((hXm.comp measurable_fst).prodMk (hg.comp ((meas_enc.comp measurable_fst).prodMk measurable_snd))) N10_9Fin.measurableSet_on
    have e : {p | N p} = {p : Walls × HField | closure (points w.2) ⊆ points (E p.1)}ᶜ ∪ ({p | X p.1 = pt (q m)} ∪ {p | X p.1 ∈ (g (enc p.1, p.2)).trace}ᶜ) := by
      ext p
      simp only [N, mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact m1.compl.union (m2.union m3.compl)
  have key : ∀ᵐ p ∂((lawAt k u q j).map (wal L R j)).prod (plainHeights (dual k)).law, N p := by
    refine (Measure.ae_prod_iff_ae_ae hNm).2 ?_
    have h1 : ∀ᵐ p ∂(lawAt k u q j).map (fun h => (wal L R j h, Fie.rw' k u q L R j h)), ∃ h, wal L R j h = p.1 ∧ Fie.rw' k u q L R j h = p.2 ∧
        Dsk k u q L R j h ∧ (E (wal L R j h) = dsk k u q L R j h ∧ X (wal L R j h) = (len k u q L R j h).chartAt (q j) (pt v)) ∧
          g (enc (wal L R j h), Fie.rw' k u q L R j h) = c h := by
      refine wal_ae (std_at j) hZ hT ((dsk_ae B hf j).mono fun h d => d.codd) ?_
      filter_upwards [dsk_ae B hf j, hEe, hge] with h a1 a2 a3 using ⟨h, rfl, rfl, a1, a2, a3⟩
    rw [hK'] at h1
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with a ha
    obtain ⟨T₀, h₀, rfl, -, d, ⟨e1, e2⟩, -⟩ := ha.exists
    by_cases hs : closure (points w.2) ⊆ points (E (wal L R j h₀))
    swap
    · exact ae_of_all _ fun T h => absurd h hs
    obtain ⟨x, hx⟩ := point_chart d.valid (q j) hv
    by_cases hxm : q m = x
    · exact ae_of_all _ fun T _ h => absurd (e2.trans (hx.trans (by rw [hxm]))) h
    filter_upwards [ha, miss_lens B.flow d.valid d.inj (z₀ := q j) hw hz (by rw [e1] at hs; exact hs) hxm θ] with T hT₀ hT _ _
    obtain ⟨h, b1, b2, -, -, b3⟩ := hT₀
    show X (wal L R j h₀) ∉ (g (enc (wal L R j h₀), T)).trace
    rw [e2, hx, ← b1, ← b2, b3]
    show pt x ∉ (if _ then _ else _ : Curve).trace
    rw [b1, ite_eq_left hs, ← sec_congr (L := L) j h]
    refine hT (sec k L j h) ?_
    rw [← b2]
    unfold Fie.rw' len
    rw [b1]
  rw [← hK'] at key
  filter_upwards [ae_of_ae_map (hZ.prodMk hT) key, hEe, hge] with h h1 he h3 hs hne
  obtain ⟨e1, e2⟩ := he
  have h4 := h1 (by rw [e1]; exact hs) (by rw [e2]; exact hne)
  rw [e2, h3] at h4
  have h5 : c h = cod k θ (q m) w (restrictField w.2 h) := ite_eq_left (by rw [e1]; exact hs)
  rwa [h5] at h4

end IGBlueprint.Lib.N36_2Fin
