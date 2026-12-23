import IGBlueprint.Lib.N53_1FinKHit
import IGBlueprint.Lib.N53_1FinKRch
import IGBlueprint.Lib.N47_2FinPieRay

/-!
# Node 53.1, `HostStep`: the plane rays inside a disk follow the curves of the half-plane

`str_chart`: one fixed disk; the new stretches of a plane curve inside the disk are pieces of the images of the curves of a dense list of the
half-plane. `str_cell`: the same for the chosen disk of the future, for almost every plane field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Basis Pair codeO ratW ratW_basis RatIx pullW ChartOk ae_chart ae_codes half_greenian New contOn_atInfinity injOn_atInfinity)
open IGBlueprint.Lib.N28_4Fin (plaw sd good isProb_plaw)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N36_2Fin (ang exists_version prj arl lens_conf uns_eq restrict_pull atInf_eq Wp Wh dsa lawR rwa' Cel inR inR_null)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_4)

variable {k : ℝ}

/-- The pieces of the curve `C₂` are pieces of the images of the curves `R p`. -/
def Pcs {ι : Type} (C₂ : Curve) (R : ι → Curve) : Prop :=
  ∀ r a b : ℚ, (0 : ℝ) < r → (r : ℝ) < a → (a : ℝ) < b → (b : ℝ) ≤ 1 → New C₂.rep r b → ∃ p, (C₂.part a b).subarc (R p)

/-- **One disk.** -/
theorem str_chart (hk : flowing k) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {l : Lens} {z v : ℂ} (hv : l.valid) (hi : InjOn l.project H)
    {i₂ : Wp} (hvi : v ∈ points (ratW _ i₂).1) (hW : closure (points (ratW _ i₂).2) ⊆ points (l.window z)) (e : Side)
    {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q) {w : ι → Window × Window} (hw : Basis (points hWin) w) :
    ∀ᵐ g ∂gffLaw hWin m, ∀ h : PlaneField, g = l.unsigned k z h →
      Pcs (codeO (sd k) v (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h))
        fun p : Ix q w => (cds k (ang e) q w g p).map (l.chartAt z) := by
  obtain ⟨V, hV, C⟩ := lens_conf hv hi z
  set F := prj l z with hF
  set G := Function.invFunOn F (points hWin) with hG
  have hwu := ratW_basis (univ : Set ℂ)
  let j₂ : {l // closure (points (ratW (univ : Set ℂ) l).2) ⊆ points V} := ⟨i₂, hW.trans hV.ge⟩
  have hB := C.pull_basis hwu (subset_univ _)
  have p2 := hB.pair j₂
  have hP := hwu.pair i₂
  have s12 : points (ratW _ i₂).1 ⊆ points (ratW _ i₂).2 := subset_closure.trans hP.ins.2
  have s2 : points (ratW _ i₂).2 ⊆ points V := subset_closure.trans j₂.2
  have e1 : points (pullW G (ratW _) (points V) j₂).1 = G '' points (ratW _ i₂).1 := C.homeo.symm.points_imW (s12.trans s2)
  have hz : G v ∈ points (pullW G (ratW _) (points V) j₂).1 := by rw [e1]; exact mem_image_of_mem _ hvi
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have f1 := ae_codes hk (N47_2Fin.Pie.shortHelpers hk) (exists_version hk) hHG hHt hHc hm (ang e) p2 hz hq hw
  have f2 : ∀ᵐ g ∂gffLaw hWin m, ∀ (U : Window) (h : Fld U), V ≤ U →
      (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points hWin →
        restrictField O g = pullAdd O F (fun v => -chi k * arl l v) h) →
      ChartOk k (ang e * (Seed.flow k 0 0).σ) hWin V F G (fun _ => v) id (ratW (univ : Set ℂ)) g h :=
    ae_chart hk (exists_version hk) C hHG hHt hHc le_rfl hm (ang e) hwu (subset_univ _)
  have f3 : ∀ᵐ g ∂gffLaw hWin m, ∀ p : Ix q w, (cds k (ang e) q w g p).trace ⊆ pt '' closure (points (w p.1.2).1) :=
    ae_all_iff.2 fun p => N43_1Fin.ae_trace hk (exists_version hk) hHG hHt hHc hm (ang e) (hw.pair p.1.2) p.2
  filter_upwards [f1, f2, f3] with g g1 g2 g3 h hh
  have hch := g2 ⊤ h le_top fun O _ hO => by
    rw [hh, uns_eq hk.1 hv hi]
    exact restrict_pull C (subset_closure.trans hO) _ h
  have heq := hch.eq 0 j₂ hvi
  have htr := hch.tr 0 j₂ hvi
  have hcF := contOn_atInfinity hWin.isOpen C.fd.continuousOn
  have hE := atInf_eq hv (z := z)
  have hRH : ∀ p : Ix q w, (cds k (ang e) q w g p).trace ⊆ pt '' H := fun p =>
    (g3 p).trans (image_mono ((hw.pair p.1.2).ins.2.trans (subset_closure.trans (hw.pair p.1.2).sub)))
  intro r a b hr hra hab hb hN
  have heq' : (codeO (.flow k 0 0) (G v) (ang e * (Seed.flow k 0 0).σ) (pullW G (ratW _) (points V) j₂).1 (pullW G (ratW _) (points V) j₂).2
      (restrictField (pullW G (ratW _) (points V) j₂).2 g)).map (atInfinity F) =
        codeO (sd k) v (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h) := heq
  rw [← heq'] at hN ⊢
  obtain ⟨p, hp⟩ := hit_sub (Φ := atInfinity F) (R := fun p : Ix q w => cds k (ang e) q w g p) (S := closure (points (pullW G (ratW _) (points V) j₂).2))
    (hcF.mono (htr.trans (image_mono p2.sub))) ((injOn_atInfinity C.bij.injOn).mono (htr.trans (image_mono p2.sub)))
    (fun p => hcF.mono (hRH p)) htr (fun t t' h0 h1 h2 h3 O hO h4 => by
      have hsub : ((codeO (.flow k 0 0) (G v) (ang e * (Seed.flow k 0 0).σ) (pullW G (ratW _) (points V) j₂).1 (pullW G (ratW _) (points V) j₂).2
          (restrictField (pullW G (ratW _) (points V) j₂).2 g)).part t t').trace ⊆ pt '' points hWin := by
        rw [N15_1.trace_part _ h0.le h1.le h2]
        exact (image_mono (Icc_subset_Icc h0.le h2)).trans (htr.trans (image_mono p2.sub))
      obtain ⟨j, l', a1, a2, a3⟩ := g1 _ rfl t t' h0 h1 h2 h3 O (points hWin) hO hWin.isOpen h4 hsub subset_rfl
      exact ⟨⟨(j, l'), a1⟩, a3⟩) hr hra hab hb hN
  refine ⟨p, ?_⟩
  show Curve.subarc _ ((cds k (ang e) q w g p).map (l.chartAt z))
  rw [← N17_2Chart.map_congr (hRH p) hE]
  exact hp

theorem new_meas {r b : ℝ} (hr : r ∈ unitInterval) (hb : b ∈ unitInterval) : MeasurableSet {c : Curve | New c.rep r b} := by
  borelize RawCurve
  have h1 : Measurable fun c : Curve => (c.rep, r, b) := CurveRepMeasurable.measurable_rep.prodMk measurable_const
  have h2 := h1 N27_5Rpm.measurableSet_new
  convert h2 using 1
  ext c
  exact ⟨fun h => ⟨hr, hb, h⟩, fun h => h.2.2⟩

/-- The property is null measurable. -/
theorem pcs_null {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {ι : Type} [Countable ι] {Y : Ω → Curve} {R : Ω → ι → Curve}
    (hY : AEMeasurable Y P) (hR : ∀ i, AEMeasurable (fun x => R x i) P) : NullMeasurableSet {x | Pcs (Y x) (R x)} P := by
  have e : {x | Pcs (Y x) (R x)} = ⋂ r : ℚ, ⋂ a : ℚ, ⋂ b : ℚ, {x | (0 : ℝ) < r → (r : ℝ) < a → (a : ℝ) < b → (b : ℝ) ≤ 1 →
      New (Y x).rep r b → ∃ i, ((Y x).part a b).subarc (R x i)} := by
    ext x; simp only [mem_iInter, mem_ofPred_eq]; rfl
  rw [e]
  refine NullMeasurableSet.iInter fun r => NullMeasurableSet.iInter fun a => NullMeasurableSet.iInter fun b => ?_
  have mp : Measurable fun c : Curve => c.part (a : ℝ) (b : ℝ) :=
    CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const (a := ((a : ℝ), (b : ℝ)))))
  have n3 : NullMeasurableSet (⋃ i, (fun x => ((Y x).part a b, R x i)) ⁻¹' {z | z.1.subarc z.2}) P :=
    NullMeasurableSet.iUnion fun i => N27_5Cnl.null_preimage ((mp.comp_aemeasurable hY).prodMk (hR i)) fun μ _ => N63_1Fin.null_subarc μ
  by_cases h : (0 : ℝ) < r ∧ (r : ℝ) < a ∧ (a : ℝ) < b ∧ (b : ℝ) ≤ 1
  swap
  · convert (MeasurableSet.univ (α := Ω)).nullMeasurableSet using 1
    exact eq_univ_of_forall fun x h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have n1 : NullMeasurableSet {x | New (Y x).rep r b} P :=
    hY.nullMeasurable (new_meas ⟨h1.le, (h2.trans h3).le.trans h4⟩ ⟨(h1.trans (h2.trans h3)).le, h4⟩)
  convert n1.compl.union n3 using 1
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_iUnion]
  constructor
  · intro h
    by_cases h5 : New (Y x).rep r b
    · exact Or.inr (h h1 h2 h3 h4 h5)
    · exact Or.inl h5
  · rintro (h | h) - - - - h5
    · exact absurd h5 h
    · exact h

/-- **The chosen disk.** -/
theorem str_cell (h2 : 2 < k) (h4 : Open34_4) (hk : flowing k) {q₀ : ℕ → ℂ} {u₀ : ℂ} (hq₀ : Sites q₀ u₀) {L R : ℕ → PlaneField → Ray}
    (T : ∀ i, N36_2Fin.Two k (q₀ i) (L i) (R i)) (i : ℕ) (w₀ : ℂ) (u : ℕ → ℂ) {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q)
    {w : ι → Window × Window} (hw : Basis (points hWin) w) :
    ∀ᵐ h ∂plaw (sd k), h ∈ inR k (q₀ i) w₀ → ∀ (n : ℕ) (i₂ : Wp) (e : Side), u n ∈ points (ratW _ i₂).1 →
      closure (points (ratW _ i₂).2) ⊆ points ((dsa k (q₀ i) w₀ (L i h) (R i h)).window (q₀ i)) →
      Pcs (codeO (sd k) (u n) (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h))
        fun p : Ix q w => (cds k (ang e) q w (rwa' k (q₀ i) w₀ (L i) (R i) h) p).map ((dsa k (q₀ i) w₀ (L i h) (R i h)).chartAt (q₀ i)) := by
  have hP := isProb_plaw (good hk)
  have hE := inR_null hk (T i) w₀
  have C := cel_four h2 h4 hk (T i) w₀
  have hp := N34_5FinDsk.prob_plain k
  have : IsFiniteMeasure (lawR k (q₀ i) w₀) := by unfold lawR; infer_instance
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : Nonempty PlaneField := ⟨0⟩
  have hF := exists_version hk
  rw [← ae_restrict_iff'₀ hE]
  show ∀ᵐ h ∂lawR k (q₀ i) w₀, _
  have G : ∀ᵐ h ∂lawR k (q₀ i) w₀, Geo k q₀ (L · h) (R · h) (N32_3Fin.ctr k h) ∧ h ∈ inR k (q₀ i) w₀ :=
    (ae_restrict_of_ae (N48_1Fin.geo4 h4 hk h2 hq₀ T)).and (ae_restrict_mem₀ hE)
  have F : ∀ᵐ h ∂lawR k (q₀ i) w₀, N36_2Fin.Fit k (L i h) (R i h) (dsa k (q₀ i) w₀ (L i h) (R i h)) ∧
      InjOn (dsa k (q₀ i) w₀ (L i h) (R i h)).project H ∧ ContinuousOn ((dsa k (q₀ i) w₀ (L i h) (R i h)).chartAt (q₀ i)) (closure half) :=
    G.mono fun h hh => ⟨(N36_2Fin.disk_ex hh.1 hh.2).1, (N36_2Fin.prj_bij hh.1 (N36_2Fin.disk_ex hh.1 hh.2).1).injOn, N36_2Fin.disk_cont hh.1 (N36_2Fin.disk_ex hh.1 hh.2).1⟩
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have key : ∀ (n : ℕ) (i₂ : Wp) (e : Side), u n ∈ points (ratW _ i₂).1 → ∀ᵐ h ∂lawR k (q₀ i) w₀,
      closure (points (ratW _ i₂).2) ⊆ points ((dsa k (q₀ i) w₀ (L i h) (R i h)).window (q₀ i)) →
      h ∈ {h | Pcs (codeO (sd k) (u n) (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 (wallSection k (L i) id h)))
        fun p : Ix q w => (cds k (ang e) q w (rwa' k (q₀ i) w₀ (L i) (R i) h) p).map ((dsa k (q₀ i) w₀ (L i h) (R i h)).chartAt (q₀ i))} := by
    intro n i₂ e hn
    have p₂ := (ratW_basis (univ : Set ℂ)).pair i₂
    have m2 : AEMeasurable (fun h : PlaneField => codeO (sd k) (u n) (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2
        (restrictField (ratW (univ : Set ℂ) i₂).2 (wallSection k (L i) id h))) (lawR k (q₀ i) w₀) := by
      have h3 : Measurable fun h : PlaneField => codeO (sd k) (u n) (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2
          (restrictField (ratW (univ : Set ℂ) i₂).2 h) :=
        (N43_1Fin.measurable_codeO (good hk) hF hn p₂.ins _).comp (N25_2.measurable_restrictField le_top)
      refine h3.aemeasurable.congr (ae_of_all _ fun h => ?_)
      exact N36_2Fin.codeO_congr (N29_12Fin.fc_restrict le_top (N36_2Fin.field_congr k (L i) h))
    have m1 : ∀ p : Ix q w, AEMeasurable (fun h => (cds k (ang e) q w (rwa' k (q₀ i) w₀ (L i) (R i) h) p).map
        ((dsa k (q₀ i) w₀ (L i h) (R i h)).chartAt (q₀ i))) (lawR k (q₀ i) w₀) := fun p =>
      C.curve (F.mono fun h hh => hh.2.2) (f := fun g => cds k (ang e) q w g p) (N47_2Fin.Pie.measurable_cds hk hF hw p)
        (C.ae hk ((N43_1Fin.ae_trace hk hF hHG hHt hHc (N36_2Fin.plain_hrm (dual k)) (ang e) (hw.pair p.1.2) p.2).mono
          fun g hg => hg.trans (N36_2Fin.cl_half (hw.pair p.1.2))))
    refine N36_2Fin.hold C.given (fun Q => N26_1Fin.stdAe_std Q) (enc := N36_2Fin.enc) N36_2Fin.meas_enc (dec := N36_2Fin.dcd)
      (G.mono fun h hh => N36_2Fin.dcd_enc (N36_2Fin.walls_codd hh.1 i))
      (Good := fun h g => ∀ h' : PlaneField, g = (dsa k (q₀ i) w₀ (L i h) (R i h)).unsigned k (q₀ i) h' →
        Pcs (codeO (sd k) (u n) (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h'))
          fun p : Ix q w => (cds k (ang e) q w g p).map ((dsa k (q₀ i) w₀ (L i h) (R i h)).chartAt (q₀ i)))
      (F.mono fun h hh hc => str_chart hk (N36_2Fin.plain_hrm (dual k)) (N36_2Fin.fit_valid hh.1) hh.2.1 hn hc e hq hw)
      (pcs_null m2 m1) (ae_of_all _ fun y h' hZ hG => ?_)
    have e : dsa k (q₀ i) w₀ (L i h') (R i h') = dsa k (q₀ i) w₀ (L i y) (R i y) := by unfold dsa; rw [hZ]
    rw [e] at hG
    exact hG _ rfl
  have key' : ∀ᵐ h ∂lawR k (q₀ i) w₀, ∀ (n : ℕ) (i₂ : Wp) (e : Side), u n ∈ points (ratW _ i₂).1 → _ :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun i₂ => ae_all_iff.2 fun e => by
      by_cases hn : u n ∈ points (ratW (univ : Set ℂ) i₂).1
      · exact (key n i₂ e hn).mono fun h hh _ => hh
      · exact ae_of_all _ fun h hh => absurd hh hn
  filter_upwards [key'] with h hh n i₂ e hn hc
  have := hh n i₂ e hn hc
  rwa [← N36_2Fin.codeO_congr (N29_12Fin.fc_restrict le_top (N36_2Fin.field_congr k (L i) h))] at this

end IGBlueprint.Lib.N53_1Fin
