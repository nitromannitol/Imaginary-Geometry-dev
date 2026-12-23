import IGBlueprint.Lib.N37_4FinTipRaa
import IGBlueprint.Lib.N37_4FinTipHst
import IGBlueprint.Lib.N37_4FinTipRid
import IGBlueprint.Lib.N37_4FinTipSmp

/-!
# Node 37.4: the partner chord

`refStep : RefStep`. Given the record of the second ray at the time of an index, the law of the field in the chart is absolutely continuous to the
field of the chord without forces. So the reading of the field is the reading of a chord which starts afresh at each first time given by the record; the
stop of the ray is such a time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N10_8Fin (Full)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive decR encR)

/-- **The good fields contain a measurable set of full measure.** -/
theorem exists_v {q : ℝ} (hq : flowing q) {G : HField → Curve} (hG : Grd q G) :
    ∃ V : Set HField, MeasurableSet V ∧ V ⊆ Vt q G ∧ ∀ᵐ x ∂paired q Word.bare, x.2 ∈ V := by
  have hpr := N4_1.isProbabilityMeasure_paired hq.1 N1_3.ordered_bare
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 : ∀ᵐ x ∂paired q Word.bare, x.2 ∈ Vt q G := by
    have h2 : ∀ᵐ x ∂paired q Word.bare, ∀ i ∈ {i : Chx | i.Ok}, restrictField i.N₁.middle.inside x.2 ∈ Vn q i.N₁.middle.inside ∧
        rdr q i.N₁ (restrictField i.N₁.middle.inside x.2) = x.1.through i.N₁.inner.edge.trace :=
      (ae_ball_iff countable_ok).2 fun i hi => (vn_ae hq.1 (N4_1.inside_le_hWin hi.valid₁.2.1)).and (rdr_spec hq hi.valid₁).2
    filter_upwards [h2, hG.read, ae_core hq] with x h3 h4 h5
    show (G x.2).Simple ∧ halfChord (G x.2) ∧ _
    rw [h4]
    exact ⟨h5.simple, h5.chord, fun i hi => h3 i hi⟩
  have h6 : ∀ᵐ k ∂(paired q Word.bare).map Prod.snd, k ∈ Vt q G :=
    N22_1Fin.ae_map_of_ae' measurable_snd (stdAe_std _) (stdAe_std _) h1
  refine ⟨(toMeasurable ((paired q Word.bare).map Prod.snd) (Vt q G)ᶜ)ᶜ, (measurableSet_toMeasurable _ _).compl,
    compl_subset_comm.1 (subset_toMeasurable _ _), ?_⟩
  refine ae_of_ae_map measurable_snd.aemeasurable (p := fun k => k ∈ (toMeasurable ((paired q Word.bare).map Prod.snd) (Vt q G)ᶜ)ᶜ) ?_
  rw [ae_iff]
  have e : {k | ¬ k ∈ (toMeasurable ((paired q Word.bare).map Prod.snd) (Vt q G)ᶜ)ᶜ} = toMeasurable ((paired q Word.bare).map Prod.snd) (Vt q G)ᶜ := by
    ext k; exact not_not
  rw [e, measure_toMeasurable]
  exact ae_iff.1 h6

/-- **The facts of the reference chord.** -/
theorem ae_e0 {q : ℝ} (hq : flowing q) {N : Nest} (hN : N.valid) : ∀ᵐ w ∂coupled q Word.bare,
    Full Word.bare w.1 ∧ Core w.1.path ∧ rdr q N (restrictField N.middle.inside w.2) = w.1.path.through N.inner.edge.trace := by
  have h1 : ∀ᵐ a ∂stageLaw q Word.bare, Full Word.bare a := N10_8Fin.ae_full ⟨hq.1, hq.2.le⟩ legal_bare
  rw [← N15_6.coupled_fst hq.1 legal_bare.1] at h1
  have h2 := ae_of_ae_map (N37_3.aemeasurable_pathPair hq.1 legal_bare.1) ((ae_core hq).and (rdr_spec hq hN).2)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, h2] with w h3 h4 using ⟨h3, h4.1, h4.2⟩

variable {p : Seed} {U C : Window} {a : Ray} {J : Measure (MaxPair U)} {n : ℕ} {i : Chx}

/-- **The partner from the reference chord**, for one sample. -/
theorem ptn_of {S : PrefixStop} {G : HField → Curve} {V : Set HField} {y : MaxPair U} {T : ℝ} (hS : S.Valid) (hy : TGd U y.1)
    (hO : OwnR p U y) (hT : THit U C S y.1 T) (hTn : T < Ray.endTime U y.1 n) (hI : IdxAt p U C a y.1 n T i) (hVt : V ⊆ Vt p.q G)
    {j : ℝ × N28_2Fin.RayStd → Curve} (hj : Bt U C y.1 i.s = j (Rc U n i.s y)) {Φ : ℝ × N28_2Fin.RayStd → SphereMap}
    (hΦ : ∀ r, ContinuousOn (Φ r) (closure half)) (hχ : ∀ z ∈ closure (kcap i.h i.a₂), Φ (Rc U n i.s y) (pt z) = pt (i.χ p.ρ (y.1 n) z))
    {𝒳 : (ℝ × N28_2Fin.RayStd) × Fld U → Fld i.N₀.middle.inside}
    (hX : ∃ Λ α, Brs (i.χ p.ρ (y.1 n)) Λ α ∧ ∀ k, 𝒳 (Rc U n i.s y, k) = fldIn p i.N₀ (i.χ p.ρ (y.1 n)) Λ α k)
    {w : Stage × HField} (h1 : restrictField i.N₀.middle.inside w.2 = 𝒳 (Rc U n i.s y, y.2))
    (h2 : Full Word.bare w.1 ∧ Core w.1.path ∧ rdr p.q i.N₀ (restrictField i.N₀.middle.inside w.2) = w.1.path.through i.N₀.inner.edge.trace)
    (h3 : Rgl p.q w.1) (h4 : Fresh p.q G V (reachS S.hits (j (Rc U n i.s y)) (Φ (Rc U n i.s y))) w) :
    ∃ a k t, Ptn p G i (y.1 n) y.2 T (Ray.endTime U y.1 n) a k t := by
  have hi := hI.ok
  have hsn := hI.lt.trans hTn
  have hg := hy.fine.walks.geo n
  have hKo := N24_3Fin.hull_trace hg hsn.le
  have hd := hI.fit.χ_diff hi hKo
  have hinj := hI.fit.χ_inj hi hKo
  have hmU : MapsTo (i.χ p.ρ (y.1 n)) H (points U) := fun z hz => Wn_le (hI.off hz)
  obtain ⟨Λ, α, hb, he⟩ := hX
  rw [he] at h1
  obtain ⟨o1, o2⟩ := hO n i hi hsn hI.fit
  obtain ⟨o3, o4⟩ := o2 Λ α hb
  have h5 : i.tl p.ρ (y.1 n) (Ray.endTime U y.1 n) = w.1.path.through i.N₀.inner.edge.trace := by rw [← o4, ← h1]; exact h2.2.2
  obtain ⟨T', hT', σ, hP⟩ := exists_pclk h2.1 h2.2.1 hi hI.fit hg hI.lt hTn (fun u hu => hI.ride u hu) h5 o1
  have h2' : 0 < (i.a₂ : ℝ) := hi.h₁.trans hi.h₂
  have h0 : Φ (Rc U n i.s y) (pt 0) = pt ((y.1 n).η i.s) := by
    rw [hχ 0 (N27_3Fin.zero_mem_cap hi.hh h2'), chi_origin hi hg hsn.le]
  have h6 := hset_stop hy.fine hS hT hI.lt hI.face hT' hP h3 (hΦ _) (fun z hz => hχ z hz.1) h0
  rw [hj] at h6
  have h7 : 0 < (σ T).toNNReal := by
    have h8 : σ i.s < σ T := hP.mono ⟨le_rfl, (hI.lt.trans hP.lt).le⟩ ⟨hI.lt.le, hP.lt.le⟩ hI.lt
    rw [hP.zero] at h8
    exact Real.toNNReal_pos.2 h8
  obtain ⟨h8, h9⟩ := h4 _ h7 h6
  refine ⟨w.1, w.2, (σ T).toNNReal, h3, fun Λ' α' hb' => ?_, ⟨T', hT', σ, hP⟩, h8, hVt h9⟩
  rw [h1]
  exact (fldIn_eq hi.valid₀ hd hinj hmU hb hb' o3).symm

/-- **The partner in one fibre**, for one stop and one index. -/
theorem ref_fib (hq : flowing p.q) (h : Fib p U a J) (hO : ∀ᵐ y ∂J, OwnR p U y) {S : PrefixStop} (hS : S.Valid) {G : HField → Curve} (hG : Grd p.q G)
    (n : ℕ) (hi : i.Ok) : ∀ᵐ y ∂J, Ev U C S y.1 → Tt U C S y.1 < Ray.endTime U y.1 n →
      IdxAt p U C a y.1 n (Tt U C S y.1) i → ∃ a k t, Ptn p G i (y.1 n) y.2 (Tt U C S y.1) (Ray.endTime U y.1 n) a k t := by
  have := h.prob
  have : StandardBorelSpace (Fld i.N₀.middle.inside) := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨y₀, hy₀⟩ := h.rg.exists
  have hVU : points (exhauster U n) ⊆ points U := fun z hz => (hy₀.ex.1 n).1.2.2.2 (subset_closure hz)
  obtain ⟨κ, hK, hκ⟩ := h.ker n i.s
  obtain ⟨𝒳, hXm, hX⟩ := exists_read (p := p) (n := n) hi hVU
  obtain ⟨Φ, hΦc, hΦm, hΦ⟩ := exists_chart (p := p) (U := U) (n := n) hi
  obtain ⟨j, hj, hje⟩ := exists_part (C := C) (n := n) h i.s
  obtain ⟨V, hV, hVt, hVp⟩ := exists_v hq hG
  have hac := read_ac hq h hO hi hVU hK hκ
  have hπ : Measurable fun k : HField => restrictField i.N₀.middle.inside k := N37_3.measurable_restrict_middle hi.valid₀
  have hE := ae_e0 hq hi.valid₀
  have key := ref_fresh (𝓗 := S.hits) (j := j) (Φ := Φ) (V := V) hK hXm hπ hq hj.aemeasurable (ae_of_all _ hΦc) (fun w _ => (hΦm w).aemeasurable) hS.1
    hG.meas hG.half hG.read hV hVp hE
    (q := fun y => Ev U C S y.1 ∧ Tt U C S y.1 < Ray.endTime U y.1 n ∧ IdxAt p U C a y.1 n (Tt U C S y.1) i) (by
      filter_upwards [hac, h.good] with y h1 h2 h3
      have h4 := h3.2.2.lt.trans h3.2.1
      obtain ⟨Λ, α, hb, he⟩ := hX y h2 h4 h3.2.2.fit
      have h5 := h1 h4 h3.2.2.fit h3.2.2.off Λ α hb
      rw [show (fun f => 𝒳 (Rc U n i.s y, f)) = fun k => fldIn p i.N₀ (i.χ p.ρ (y.1 n)) Λ α k from funext he]
      exact h5)
  filter_upwards [key, h.good, hO, hje] with y h1 h2 h3 h4 h5 h6 h7
  obtain ⟨w, k1, k2, k3, k4⟩ := h1 ⟨h5, h6, h7⟩
  have h8 := h7.lt.trans h6
  exact ptn_of hS h2 h3 (Tt_hit h2.fine hS h5) h6 h7 hVt (h4 ⟨h8, h7.face⟩) hΦc (hΦ y h2 h8 h7.fit) (hX y h2 h8 h7.fit) k1 k2 k3 k4

/-- **The partner exists**, almost surely. -/
theorem refStep : RefStep := by
  intro p U θ m Q hd K hK
  have hQ := isProb hd
  have hs := N37_2Fin.samples_sv hd
  have hq : flowing p.q := ⟨hs.1.1, hs.2.1⟩
  filter_upwards [ae_fib' hd hK, fibre_can hK (R := fun z => OwnR p U z.2) (own_can hd)] with z h1 h2 C S _ hS G hG
  have h3 : ∀ᵐ y ∂K z.1, ∀ n : ℕ, ∀ i ∈ {i : Chx | i.Ok}, Ev U C S y.1 → Tt U C S y.1 < Ray.endTime U y.1 n →
      IdxAt p U C z.1 y.1 n (Tt U C S y.1) i → ∃ a k t, Ptn p G i (y.1 n) y.2 (Tt U C S y.1) (Ray.endTime U y.1 n) a k t :=
    ae_all_iff.2 fun n => (ae_ball_iff countable_ok).2 fun i hi => ref_fib hq h1 h2 hS hG n hi
  filter_upwards [h3] with y h4 h5 n i h6 h7 using h4 n i h7.ok h5 h6 h7

end IGBlueprint.Lib.N37_4Fin
