import IGBlueprint.Lib.N11_4SdpBox
import IGBlueprint.Lib.N8_4FinDie
import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N11_4RdmFlank

/-!
# Node 11.4, one pass: the fronts of the first chord

`first_end`: the first chord of a pass with positive wall at its start ends at the pole or at a point of the wall with value `≤ 0`.
`front_iff`: a front of a curve in a set `O` is the front of each prefix which ends off `O`. `frontStep`: `FrontStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Spf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sdp IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_4Strokes
open IGBlueprint.Lib.N7_3Fin (Fit)

attribute [local instance] PathMeasurable.sph_borel
attribute [-instance] IGBlueprint.curveTopology

variable {k : ℝ} {t : Side} {w : Wall}

/-! ### The first chord -/

/-- If a chord can start at once, no connector is crossed. -/
theorem connected_ready (h : (passWord k t w).ready) : connected k t w = Cursor.beginPass k t w 0 := by
  unfold connected
  refine Function.iterate_fixed ?_ _
  show (if _ then _ else _) = _
  exact ite_eq_left (Or.inr h)

theorem pass_fit (hk : ordinary k) (hw : w.valid) (hr : (passWord k t w).ready) : ∀ᵐ a ∂stageLaw k (passWord k t w), Fit t (passWord k t w) a :=
  N8_1Fin.aeFit hk t _ hr fun _ h => (N8_4Fin.pw_cum t hw h).2.ge

/-- **Where the first chord ends.** -/
theorem first_end (hk : ordinary k) (hw : w.valid) {a : Stage} (ha : Fit t (passWord k t w) a) :
    a.path.finish = pole ∨ ∃ r : ℝ, 0 < r ∧ w.val r ≤ 0 ∧ a.path.finish = realPt (t.sign * r) := by
  by_cases hl : a.life = ⊤
  · left; rw [N7_3Fin.finish_eq ha.gen, ite_eq_left hl]
  right
  obtain ⟨x, S, -, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  obtain ⟨A, hA⟩ := N8_4Fin.ax_of_stop S
  have h := N8_4Fin.cum_land hk (N7_3Fin.passWord_ordered hw) ha hl hA
  rw [(N8_4Fin.pw_cum t hw hA.pos.le).1] at h
  refine ⟨t.sign * x, hA.pos, by linarith, ?_⟩
  rw [N8_4Fin.ss]; exact S.fin

/-! ### Fronts of prefixes -/

/-- A curve in the closed half plane, and a prefix which ends off `O`: they have the same fronts, if the fronts are in `O`. -/
theorem front_iff {F : BoxData} {N : ℕ} {H : ℝ} (hF : F.valid N H) {O : Set Sph}
    (hO : ∀ c : Curve, c.trace ⊆ closure half → F.front c → c.trace ⊆ O) {a c : Curve} (hac : a.Prefix c) (hc : c.trace ⊆ closure half) (ha : a.finish ∉ O) :
    (a ∈ F.startEvent ↔ c ∈ F.startEvent) ∧ (a ∈ F.startEvent → F.box.toW a = F.box.toW c) := by
  have hW : IsClosed F.box.w := N11_3Fin.w_closed hF.1
  have hA := N11_3Fin.front_arcs hF
  obtain ⟨τ, hτ, rfl⟩ := hac
  by_cases hit : ∃ u ∈ unitInterval, (c.part 0 τ).run u ∈ F.box.w
  · have e : F.box.toW (c.part 0 τ) = F.box.toW c := N7_4.through_part_eq_of_hits c hW hτ.1 hτ.2 hit
    refine ⟨?_, fun _ => e⟩
    show F.front (F.box.toW _) ↔ F.front (F.box.toW _)
    rw [e]
  · have h1 : c.part 0 τ ∉ F.startEvent := fun h => by
      have h2 : (F.box.toW (c.part 0 τ)).finish ∈ F.box.w := hA.fin _ h
      obtain ⟨u, hu, e⟩ := R11w.Rdm.through_sub (c.part 0 τ) F.box.w (N7_3Fin.finish_mem _)
      exact hit ⟨u, hu, e ▸ h2⟩
    have h2 : c ∉ F.startEvent := fun h => by
      set σ := c.firstTime F.box.w with hσ
      have sI : σ ∈ unitInterval := N15_3G1Cut.firstTime_mem c _
      have e : (F.box.toW c).trace = c.run '' Icc 0 σ := N15_1.trace_part c le_rfl sI.1 sI.2
      have hsub : (F.box.toW c).trace ⊆ O := hO _ ((R11w.Rdm.through_sub c _).trans hc) h
      have hfin : (F.box.toW c).finish ∈ F.box.w := hA.fin _ h
      have et : (c.part 0 τ).trace = c.run '' Icc 0 τ := N15_1.trace_part c le_rfl hτ.1 hτ.2
      obtain ⟨x, hx, ex⟩ : (F.box.toW c).finish ∈ c.run '' Icc 0 σ := e ▸ N7_3Fin.finish_mem _
      have hlt : τ < x := by
        by_contra hn
        obtain ⟨u, hu, eu⟩ : c.run x ∈ (c.part 0 τ).trace := et ▸ ⟨x, ⟨hx.1, not_lt.1 hn⟩, rfl⟩
        exact hit ⟨u, hu, by rw [eu, ex]; exact hfin⟩
      have ef : (c.part 0 τ).finish = c.run τ := N1_1J.part_finish c 0 τ
      exact ha (hsub (e ▸ ⟨τ, ⟨hτ.1, hlt.le.trans hx.2⟩, ef.symm⟩))
    exact ⟨⟨fun h => absurd h h1, fun h => absurd h h2⟩, fun h => absurd h h1⟩

/-- Two curves on one space with the same fronts have the same law of the fronts. -/
theorem law_congr {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} {X Y : Ω → Curve} (hX : AEMeasurable X J) (hY : AEMeasurable Y J) {E : Set Curve}
    (hE : MeasurableSet E) {T : Curve → Curve} (hT : Measurable T) (h : ∀ᵐ z ∂J, (X z ∈ E ↔ Y z ∈ E) ∧ (X z ∈ E → T (X z) = T (Y z))) :
    ((J.map X).restrict E).map T = ((J.map Y).restrict E).map T := by
  ext B hB
  rw [Measure.map_apply hT hB, Measure.map_apply hT hB, Measure.restrict_apply (hT hB), Measure.restrict_apply (hT hB),
    Measure.map_apply_of_aemeasurable hX ((hT hB).inter hE), Measure.map_apply_of_aemeasurable hY ((hT hB).inter hE)]
  refine measure_congr (h.mono fun z hz => propext ⟨fun ⟨h1, h2⟩ => ⟨?_, hz.1.1 h2⟩, fun ⟨h1, h2⟩ => ⟨?_, hz.1.2 h2⟩⟩)
  · show T (Y z) ∈ B
    rw [← hz.2 h2]; exact h1
  · show T (X z) ∈ B
    rw [hz.2 (hz.1.2 h2)]; exact h1

/-- **`FrontStep`.** -/
theorem frontStep : FrontStep := by
  intro k hk t w hw h0 ψ hψ mψ F N H hF O hO hp hr
  have hrd : (passWord k t w).ready := (N8_4Fin.pw_ready hk t hw).2 h0
  obtain ⟨-, h1⟩ := strokes_up k hk t w hw
  rw [connected_ready hrd] at h1
  obtain ⟨-, J, j1, j2, j3⟩ := h1 rfl
  replace j1 : J.map Prod.fst = stageLaw k (passWord k t w) := j1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have mp := PathMeasurable.aemeasurable_path (k := k) (w := passWord k t w) hk.1 hrd.1
  have mp' : AEMeasurable (fun z : Stage × Curve => z.1.path) J := (j1 ▸ mp).comp_measurable measurable_fst
  have epath : J.map (fun z : Stage × Curve => z.1.path) = chordal k (passWord k t w) := by
    unfold chordal
    rw [← j1, AEMeasurable.map_map_of_aemeasurable (by rw [j1]; exact mp) measurable_fst.aemeasurable]
    rfl
  have hhalf := up_half hk t hw
  have hhalf' := N11_3Fin.ae_trace_half hk hrd
  have m1 : AEMeasurable (fun c : Curve => c.map ψ) (upLaw k t w) := N17_2Chart.aemeasurable_map hK hψ hhalf
  have m2 : AEMeasurable (fun c : Curve => c.map ψ) (chordal k (passWord k t w)) := N17_2Chart.aemeasurable_map hK hψ hhalf'
  have mE := N11_4Rdp.meas_start hF
  have mW := N11_4Rdp.meas_toW' hF
  have e1 : (upLaw k t w).map (fun c => c.map ψ) = J.map fun z => z.2.map ψ := by
    rw [← j2, AEMeasurable.map_map_of_aemeasurable (by rw [j2]; exact m1) measurable_snd.aemeasurable]
    rfl
  have e2 : (⟨passWord k t w, ψ⟩ : ChordData).law k = J.map fun z => z.1.path.map ψ := by
    show (chordal k (passWord k t w)).map (fun c => c.map ψ) = _
    rw [← epath, AEMeasurable.map_map_of_aemeasurable (by rw [epath]; exact m2) mp']
    rfl
  have a1 : AEMeasurable (fun z : Stage × Curve => z.2.map ψ) J := (j2 ▸ m1).comp_measurable measurable_snd
  have a2 : AEMeasurable (fun z : Stage × Curve => z.1.path.map ψ) J := (epath ▸ m2).comp_aemeasurable mp'
  unfold frontLaw
  rw [e1, e2]
  refine (law_congr a2 a1 mE mW ?_).symm
  have f1 : ∀ᵐ z ∂J, Fit t (passWord k t w) z.1 := ae_of_ae_map measurable_fst.aemeasurable (by rw [j1]; exact pass_fit hk hw hrd)
  have f2 : ∀ᵐ z ∂J, z.2.trace ⊆ closure half := ae_of_ae_map measurable_snd.aemeasurable (by rw [j2]; exact hhalf)
  filter_upwards [j3, f1, f2] with z g1 g2 g3
  have g4 : z.1.path.start = pt 0 := (N4_3Start.path_start g2.gen).trans N7_3Fin.realPt_zero
  have g5 : z.1.path.Prefix z.2 := by
    have : (Curve.const (pt 0)).join (z.1.path.map id) = z.1.path := by rw [N1_1.map_id, N7_3Geometry.const_join_eq g4]
    rw [← this]; exact g1
  have g6 : z.1.path.trace ⊆ closure half := N7_3Geometry.path_in_closure_half g2.gen
  refine front_iff hF hO (N11_1Rep.prefix_map g5 (hψ.mono g3)) ?_ ?_
  · rw [(N7_3Fin.map_facts g3 hψ).2.2]
    exact (image_mono g3).trans mψ.image_subset
  · rw [(N7_3Fin.map_facts g6 hψ).2.1]
    rcases first_end hk hw g2 with e | ⟨r, r0, r1, e⟩
    · rw [e]; exact hp
    · rw [e]; exact hr r r0 r1

end IGBlueprint.Lib.N11_4Spf
