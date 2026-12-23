import IGBlueprint.Lib.N48_6FinRlm
import IGBlueprint.Lib.N48_6FinKer

/-!
# Node 48.6: the concatenation is measurable

`aem_codes`: a function which is read from every code of a Borel relation is measurable. `sec_path`: in the section of the field, the
path through the lenses gives the concatenation. `aem_low`: the points of the lower wall. `measStep`: the step `MeasStep`. At a fixed time
the value is a point of the lower wall, or it is read from the code of a lens; the code is fixed by the walls and by the law of the
field in its coordinate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk lineArc)
open IGBlueprint.Lib.N29_8Plane (Cd)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl dk_vertex dk_pk)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift secIdx measurable_secIdx secIdx_shift)
open IGBlueprint.Lib.N42_4Fin (Eq2 Gd Vl ae_gd exists_vals aem_walls aem_sector r_pos prob_wp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

variable {K : ℝ} {p : Seed} {S : ℝ → ℂ}

/-- **A function which is read from the codes is measurable.** -/
theorem aem_codes {Ω Y Z ι : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] [Countable ι] {P : Measure Ω} [IsFiniteMeasure P] (hP : StdAe P) {R : ι → Set (Ω × Y)}
    (hR : ∀ i, MeasurableSet (R i)) {f f₀ : Ω → Z} {v : Y → Z} (hv : Measurable v) (h0 : AEMeasurable f₀ P)
    (h : ∀ᵐ x ∂P, (∀ i y, (x, y) ∈ R i → v y = f x) ∧ ((∀ i y, (x, y) ∉ R i) → f x = f₀ x)) : AEMeasurable f P := by
  refine NullMeasurable.aemeasurable fun C hC => ?_
  have h1 : NullMeasurableSet (⋃ i, {x | ∃ y, (x, y) ∈ R i ∩ {q | v q.2 ∈ C}}) P :=
    .iUnion fun i => N27_1Fin.proj_null hP ((hR i).inter ((hv.comp measurable_snd) hC))
  have h2 : NullMeasurableSet (⋃ i, {x | ∃ y, (x, y) ∈ R i}) P := .iUnion fun i => N27_1Fin.proj_null hP (hR i)
  refine (h1.union (h2.compl.inter (h0.nullMeasurable hC))).congr ?_
  filter_upwards [h] with x ⟨a1, a2⟩
  refine propext ⟨?_, fun hx => ?_⟩
  · rintro (hx | ⟨hx, hx'⟩)
    · obtain ⟨i, y, b1, b2⟩ := mem_iUnion.1 hx
      show f x ∈ C
      rw [← a1 i y b1]; exact b2
    · show f x ∈ C
      rw [a2 fun i y hy => hx (mem_iUnion.2 ⟨i, y, hy⟩)]; exact hx'
  · have hx : f x ∈ C := hx
    by_cases hc : ∃ i y, (x, y) ∈ R i
    · obtain ⟨i, y, hy⟩ := hc
      exact .inl (mem_iUnion.2 ⟨i, y, hy, by show v y ∈ C; rw [a1 i y hy]; exact hx⟩)
    · have hc' : ∀ i y, (x, y) ∉ R i := fun i y hy => hc ⟨i, y, hy⟩
      refine .inr ⟨fun hx' => ?_, by show f₀ x ∈ C; rw [← a2 hc']; exact hx⟩
      obtain ⟨i, y, hy⟩ := mem_iUnion.1 hx'
      exact hc' i y hy

/-- The path in the section, and the path of the representative. -/
theorem strip_back (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) (m : ℤ)
    {S' : ℝ → ℂ} (h : strip S' = strip fun s => deck m (S s)) (cS' : Continuous S') (top' : Tendsto (Complex.re ∘ S') atBot atTop)
    (bot' : Tendsto (Complex.re ∘ S') atTop atBot) : strip S = Curve.ofFun fun t => dk (-m) (pt (stp S' t)) := by
  have hre : Complex.re ∘ (fun s => deck m (S s)) = Complex.re ∘ S := funext fun s => deck_reE m _
  have c1 : ContinuousOn (fun t => pt (stp S' t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (stp_cont cS' top' bot')
  have c2 : ContinuousOn (fun t => pt (stp (fun s => deck m (S s)) t)) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (stp_cont (S := fun s => deck m (S s)) ((deck_cont m).comp cS) (hre ▸ top) (hre ▸ bot))
  have h1 := congrArg (fun c : Curve => c.map (dk (-m))) h
  have h2 : (strip S').map (dk (-m)) = Curve.ofFun fun t => dk (-m) (pt (stp S' t)) :=
    N62_7Fin.map_ofFun c1 ((dk (-m)).continuous.comp_continuousOn c1)
  have h3 : (strip fun s => deck m (S s)).map (dk (-m)) = Curve.ofFun fun t => dk (-m) (pt (stp (fun s => deck m (S s)) t)) :=
    N62_7Fin.map_ofFun c2 ((dk (-m)).continuous.comp_continuousOn c2)
  simp only [h2, h3] at h1
  rw [h1]
  refine N1_2.ofFun_congr fun t ht => ?_
  show pt (stp S t) = dk (-m) (pt (stp (fun s => deck m (S s)) t))
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
  · rw [stp_zero, stp_zero]; exact (dk_vertex _).2.symm
  · rw [stp_one, stp_one]; exact (dk_vertex _).1.symm
  · rw [stp_mid _ h, stp_mid _ h, dk_pk, N29_5Fin.deck_add, neg_add_cancel]
    simp [deck]

/-- **The path in the section.** -/
theorem sec_path (hK : narrow K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, sectorShape K p (walls p x) ∧ ∃ T : Set Lens,
    (∀ l ∈ T, l.occupied p (walls p x) ∧ l.scaled) ∧
    Fam (wallLines p (walls p x)).1 (wallLines p (walls p x)).2 T (crd K p (sectorField p x)) ∧
    ∀ φ S', Run (wallLines p (walls p x)).1 (wallLines p (walls p x)).2 T (crd K p (sectorField p x)) φ S' →
      lowStrip K p x.rep = Curve.ofFun fun t => dk (-(secIdx p (sectorField p x))) (pt (stp S' t)) := by
  filter_upwards [realStep K p hK hp] with x a1
  obtain ⟨T, hT, hF⟩ := a1.fam hK
  obtain ⟨φ, S, R⟩ := pathStep _ _ _ _ hF
  have hG := stg_of a1 hT R
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨h1, h2⟩ := a1.shf m
  have hd : walls p x = sectorWalls p (shift x.rep (m * p.r)) := congrArg (sectorWalls p) hm
  have hs : sectorShape K p (sectorWalls p (shift x.rep (m * p.r))) := shape_shf a1.shape h1 h2
  have R' := R.deck h1 h2 fun l hl => crd_shf a1.shape (hT l hl).1 m x.rep
  have hT' : ∀ l ∈ {l | dl l (-m) ∈ T}, l.occupied p (sectorWalls p (shift x.rep (m * p.r))) ∧ l.scaled := fun l hl => by
    have h3 := occ_shf a1.shape h1 h2 (hT _ hl).1
    have h4 := scaled_dl (j := m).2 (hT _ hl).2
    rw [dl_neg'] at h3 h4
    exact ⟨h3, h4⟩
  rw [hd, hm, secIdx_shift (r_pos hp)]
  refine ⟨hs, _, hT', ⟨R'.str, R'.inc, R'.all, R'.one, R'.cpt, R'.ch⟩, fun φ' S' hR' => ?_⟩
  rw [hG.eq0]
  exact strip_back R.cS R.top R.bot m ((hG.low m).2 _ (concat_of hs hR' hT').1) hR'.cS hR'.top hR'.bot

/-- **The points of the lower wall.** -/
theorem aem_low (hp : p.sector K) (y : ℝ) :
    AEMeasurable (fun x => pt (lineArc (wallLines p (walls p x)).1.pos y)) (wpField p.r) := by
  obtain ⟨ℓ, hℓ, hv⟩ := exists_vals hp
  have hv := ae_of_ae_map (aem_walls hp) hv
  have hg := ae_of_ae_map (aem_walls hp) (ae_gd hp)
  have h1 : ∀ s : ℝ, AEMeasurable (fun x => (wallLines p (walls p x)).1.pos s) (wpField p.r) := fun s => by
    obtain ⟨u, -, -, hu⟩ := Real.exists_seq_rat_strictMono_tendsto s
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n x => (wallLines p (walls p x)).1.pos (u n)) (fun n => ?_) ?_
    · have h2 : AEMeasurable (fun x => (ℓ (walls p x)).1 (u n)) (wpField p.r) :=
        ((measurable_pi_apply (u n)).comp (measurable_fst.comp hℓ)).comp_aemeasurable (aem_walls hp)
      exact h2.congr (hv.mono fun x hx => (hx.1 (u n)).symm)
    · filter_upwards [hg] with x hx
      exact (hx.two.lo.cont.tendsto s).comp hu
  refine OnePoint.continuous_coe.measurable.comp_aemeasurable ?_
  unfold lineArc
  split_ifs
  · exact aemeasurable_const
  · exact aemeasurable_const
  · exact continuous_pk.measurable.comp_aemeasurable (h1 _)

/-- **The concatenation is measurable.** -/
theorem measStep : MeasStep := by
  intro K p hK hp
  have := prob_wp hp
  have hK0 : 0 < K := by linarith [hK.1]
  have hW := aem_walls hp
  have hF := aem_sector hp
  obtain ⟨J, hJ, hgap⟩ := N40_4Fin.fieldStep K p hp
  obtain ⟨κ, hκ, he, -⟩ := N40_4Fin.exists_cl hJ
  obtain ⟨ℓ, hℓ, hv⟩ := exists_vals hp
  obtain ⟨G, hG, hGm⟩ := exists_seen
  -- the path of a realization
  let Q : WPField p.r → (ℝ → Sph) → Prop := fun x f => ContinuousOn f (Icc 0 1) ∧
    lowStrip K p x.rep = Curve.ofFun (fun t => dk (-(secIdx p (sectorField p x))) (f t)) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      (∀ n j k c e v, Rv K p G (1 - t) n j k (ℓ (walls p x)) (κ (walls p x)) (sectorField p x) c e v → v = f t) ∧
      ((∀ n j k c e v, ¬ Rv K p G (1 - t) n j k (ℓ (walls p x)) (κ (walls p x)) (sectorField p x) c e v) →
        f t = pt (lineArc (wallLines p (walls p x)).1.pos (1 - t)))
  have hQ : ∀ᵐ x ∂wpField p.r, ∃ f, Q x f := by
    filter_upwards [sec_path hK hp, ae_of_ae_map hW hv, ae_of_ae_map hW (ae_gd hp), ae_of_ae_map hW hgap, ae_of_ae_map hW he]
      with x ⟨hs, T, hT, HF, hlow⟩ a2 a3 a4 a5
    obtain ⟨u, w, t₀, t₁, hC, W, W'⟩ := exists_wal HF.str HF.inc HF.all HF.one
    have R := HF.run W hC W'
    have hlaw : ∀ l : Lens, l.occupied p (walls p x) → HasLawOn (κ (walls p x)) (l.field p 0) (gapHeights p.q).law := a5 ▸ a4.2
    refine ⟨_, OnePoint.continuous_coe.comp_continuousOn (stp_cont R.cS R.top R.bot), hlow _ _ R, fun t ht => ⟨fun n j k c e v hR => ?_, fun hn => ?_⟩⟩
    · rw [rv_val hG a3 a2 hs hlaw hT HF W hR]; exact (HF.stp_pth W ht).symm
    · refine (HF.stp_pth W ht).trans (can_wall ?_)
      by_contra hy
      obtain ⟨n, j, k, c, e, v, h⟩ := rv_ex hG a3 a2 hlaw hT HF W ⟨by linarith [ht.2], by linarith [ht.1]⟩ hy
      exact hn n j k c e v h
  have hE : ∃ E : WPField p.r → ℝ → Sph, ∀ᵐ x ∂wpField p.r, Q x (E x) := by
    have h1 : ∀ x, ∃ f, (∃ f, Q x f) → Q x f := fun x => by
      by_cases h : ∃ f, Q x f
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨fun _ => pole, fun h' => absurd h' h⟩
    choose E h2 using h1
    exact ⟨E, hQ.mono h2⟩
  obtain ⟨E, hE⟩ := hE
  -- the values at a fixed time
  have hval : ∀ t ∈ Icc (0:ℝ) 1, AEMeasurable (fun x => E x t) (wpField p.r) := fun t ht => by
    have : StandardBorelSpace Sph := inferInstance
    refine aem_codes (N40_4Fin.stdAe_wp (r_pos hp)) (Y := (Cd × Eq2) × Sph) (ι := ℕ × ℕ × ℤ)
      (R := fun i => {z | Rv K p G (1 - t) i.1 i.2.1 i.2.2 (ℓ (hW.mk _ z.1)) (κ (hW.mk _ z.1)) (hF.mk _ z.1) z.2.1.1 z.2.1.2 z.2.2})
      (fun i => meas_rv hK0 hGm κ hW.measurable_mk (hℓ.comp hW.measurable_mk) hF.measurable_mk _ _ _ _) (v := Prod.snd) measurable_snd
      (aem_low hp (1 - t)) ?_
    filter_upwards [hE, hW.ae_eq_mk, hF.ae_eq_mk] with x a1 a2 a3
    obtain ⟨b1, b2⟩ := a1.2.2 t ht
    refine ⟨fun i y hy => ?_, fun hn => b2 fun n j k c e v h => ?_⟩
    · have hy : Rv _ _ _ _ _ _ _ _ _ _ _ _ _ := hy
      rw [← a2, ← a3] at hy
      exact b1 _ _ _ _ _ _ hy
    · refine hn (n, j, k) ((c, e), v) ?_
      show Rv _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [← a2, ← a3]; exact h
  have hm : ∀ t ∈ Icc (0:ℝ) 1, AEMeasurable (fun x => dk (-(secIdx p (sectorField p x))) (E x t)) (wpField p.r) := fun t ht => by
    refine ⟨fun x => dk (-(secIdx p (hF.mk _ x))) ((hval t ht).mk _ x), N40_2Rep.meas_index
      (y := fun (m : ℤ) x => dk (-m) ((hval t ht).mk _ x)) ((measurable_secIdx p).comp hF.measurable_mk) (fun m =>
        (dk (-m)).continuous.measurable.comp (hval t ht).measurable_mk), ?_⟩
    filter_upwards [hF.ae_eq_mk, (hval t ht).ae_eq_mk] with x a1 a2
    rw [← a1, ← a2]
  refine (N28_2P3.aemeas_curve (E := fun t x => dk (-(secIdx p (sectorField p x))) (E x t)) (fun u => hm u u.2) ?_).congr ?_
  · filter_upwards [hE] with x a1
    exact (dk _).continuous.comp (continuousOn_iff_continuous_domRestrict.1 a1.1)
  · filter_upwards [hE] with x a1
    exact a1.2.1.symm

end IGBlueprint.Lib.N48_6Fin
