import IGBlueprint.Lib.N72_0FinVsa

/-!
# Node 72.0: the ray of the plane through a chart of the past

`vis_on`: if the field of the disk, seen from the domain of the past and a word, is a free field, then almost surely the line of minus this field from the
centre goes, in the chart of the past, to the line of the field of the plane from zero, near the source.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Vis

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N34_5Fin (chart_diff chart_inj chart_val)

/-- A space with a measurable injective code is standard. -/
theorem std_of_code {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] {c : Ω → S} {d : S → Ω} (hc : Measurable c) (hd : Measurable d)
    (h : ∀ x, d (c x) = x) : StandardBorelSpace Ω := by
  have h1 : range c = {s | c (d s) = s} := by
    ext s; exact ⟨fun ⟨x, e⟩ => by rw [← e]; show c (d (c x)) = c x; rw [h], fun e => ⟨d s, e⟩⟩
  have h2 : MeasurableSet (range c) := by rw [h1]; exact measurableSet_eq_fun (hc.comp hd) measurable_id
  have h3 : MeasurableEmbedding c := MeasurableEmbedding.of_measurable_inverse hc h2 hd h
  have h4 : StandardBorelSpace (range c) := h2.standardBorel
  let e := h3.equivRange
  let := upgradeStandardBorel (range c)
  let t : TopologicalSpace Ω := TopologicalSpace.induced e inferInstance
  have h5 : @PolishSpace Ω t := e.toEquiv.polishSpace_induced
  have h6 : @BorelSpace Ω t _ := ⟨by rw [borel_comap, ← BorelSpace.measurable_eq]; exact e.measurableEmbedding.comap_eq.symm⟩
  infer_instance

theorem std_mod {r : ℝ} (hr : 0 < r) : StandardBorelSpace (WPField r) := by
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  exact std_of_code (c := fun g : WPField r => (g.rep : PlaneField)) (N21_2.measurable_rep hr) (N21_2.measurable_reduce _) (N21_2.reduce_rep hr)

variable {p : Seed} {U : Window} {s s' : ℝ} {F F' : SphereMap} {m : ℂ → ℝ}

/-- Two normalized charts of one domain are the same for all purposes. -/
theorem same (h : normalizedDisk U s F) (h' : normalizedDisk U s' F') : s = s' ∧ EqOn (localCoord F) (localCoord F') D := by
  obtain ⟨H, -, hH⟩ := N46_3Fin.exists_reads 0 (Metric.mem_ball_self one_pos)
  have e : s = s' := congrArg Prod.fst ((hH U s F h).symm.trans (hH U s' F' h'))
  subst e
  exact ⟨rfl, fun z hz => congrArg value (N46_3Fin.chart_same h' h hz)⟩

theorem tm_same (h : normalizedDisk U s F) (h' : normalizedDisk U s' F') : tm p F s = tm p F' s' := by
  obtain ⟨rfl, e⟩ := same h h'
  obtain ⟨e1, e2⟩ := N53_4Fin.logs_same e (-s)
  unfold tm; rw [e1, e2]

theorem E_same (h : normalizedDisk U s F) (h' : normalizedDisk U s' F') {m m' : ℂ → ℝ} : (dat U s F m).E = (dat U s' F' m').E := by
  obtain ⟨rfl, e⟩ := same h h'
  funext v
  show v + logRatio D (localCoord F) (-s) _ = v + logRatio D (localCoord F') (-s) _
  rw [(N53_4Fin.logs_same e (-s)).1]

/-- The time and the chart of a domain. -/
def ch (U : Window) : ℝ × SphereMap := if h : ∃ q : ℝ × SphereMap, normalizedDisk U q.1 q.2 then h.choose else (0, id)

theorem ch_ok (h : normalizedDisk U s F) : normalizedDisk U (ch U).1 (ch U).2 := by
  have h1 : ∃ q : ℝ × SphereMap, normalizedDisk U q.1 q.2 := ⟨(s, F), h⟩
  unfold ch; rw [dite_eq_left h1]; exact h1.choose_spec

/-- The datum read from the code of the domain. -/
def cdat (U : Window) (m : ℂ → ℝ) : Dat := dat U (ch U).1 (ch U).2 m

theorem vis_on {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {Q : Measure Ω} [IsFiniteMeasure Q] (hp : p.good) (hq : flowing p.q)
    {θ : ℝ} {B₁ O₁ B₂ O₂ : Window} (h1 : Ob (.proper dWin 0) 0 B₁ O₁) (hB : closure (points B₁) ⊆ Metric.ball 0 1)
    (h2 : ∀ (U : Window) (m : ℂ → ℝ), insideCompactly O₂ U → Ob (.proper U m) 0 B₂ O₂)
    {c₁ : Fld O₁ → RayPath} {c₂ : Fld O₂ → RayPath}
    (hc₁ : Reads p θ B₁ O₁ c₁) (hl₁ : ∀ φ, Ln p B₁ (rayDecode (c₁ φ))) (hc₂ : Reads p θ B₂ O₂ c₂) (hl₂ : ∀ φ, Ln p B₂ (rayDecode (c₂ φ)))
    {V : Ω → Window} {s : Ω → ℝ} {F : Ω → SphereMap} {W : Ω → ℝ × ℝ} {H : Ω → PlaneField} {X : Ω → DiskField} {M : ℝ × ℝ → ℂ → ℝ}
    (hV : AEMeasurable V Q) (hW : AEMeasurable W Q) (hH : AEMeasurable H Q)
    (hF : ∀ᵐ x ∂Q, normalizedDisk (V x) (s x) (F x))
    (hX : ∀ᵐ x ∂Q, X x = pullAdd dWin (localCoord (F x)) (tm p (F x) (s x)) (-(H x)))
    (hG : Given Q (fun x => (N2_3.wcode (V x), W x)) X fun z => gffLaw dWin (M z.2)) (hM : ∀ y, properData dWin (M y)) :
    ∀ᵐ x ∂Q, insideCompactly O₂ (V x) →
      On (dat (V x) (s x) (F x) 0).E (rayDecode (c₁ (restrictField O₁ (-(X x))))).tipLog (rayDecode (c₂ (restrictField O₂ (H x)))).tipLog
        ((rayDecode (c₁ (restrictField O₁ (-(X x))))).exitTime B₁) ((rayDecode (c₂ (restrictField O₂ (H x)))).exitTime B₂) := by
  have hdD : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  let Z₀ : Ω → (N2_3.DiskIdx → Bool) × (ℝ × ℝ) := fun x => (N2_3.wcode (V x), W x)
  have hZ₀ : AEMeasurable Z₀ Q := (N2_3.measurable_wcode.comp_aemeasurable hV).prodMk hW
  let Z := hZ₀.mk Z₀
  have hZe : Z₀ =ᵐ[Q] Z := hZ₀.ae_eq_mk
  have hneg : Measurable fun T : DiskField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  have hΦ₀ : AEMeasurable (fun x => -(X x)) Q := hneg.comp_aemeasurable hG.2.1
  let Φ := hΦ₀.mk _
  have hΦe : (fun x => -(X x)) =ᵐ[Q] Φ := hΦ₀.ae_eq_mk
  have hG₀ : AEMeasurable (fun x => restrictField O₂ (H x)) Q := (N25_2.measurable_restrictField le_top).comp_aemeasurable hH
  let G := hG₀.mk _
  have hGe : (fun x => restrictField O₂ (H x)) =ᵐ[Q] G := hG₀.ae_eq_mk
  let Dt : (N2_3.DiskIdx → Bool) × (ℝ × ℝ) → Dat := fun z => cdat (N2_3.wdec z.1) (fun w => -M z.2 w)
  have hDt : ∀ x, Z₀ x = Z x → Dt (Z x) = cdat (V x) fun w => -M (W x) w := fun x e => by
    rw [← e]; show cdat (N2_3.wdec (N2_3.wcode (V x))) _ = _; rw [N2_3.wdec_wcode]
  have hK : Given Q Z Φ fun z => gffLaw dWin (Dt z).m := by
    have k1 := N29_2.given_comp_output hG hneg
    have k2 := N25_1Fin.given_congr (N27_1Fin.given_congr k1 hZe) hΦe
    have e : (fun z : (N2_3.DiskIdx → Bool) × (ℝ × ℝ) => (gffLaw dWin (M z.2)).map fun T => -T) = fun z => gffLaw dWin (Dt z).m := by
      funext z
      exact N34_5FinDsk.neg_law (hM z.2).1.2 (fun w hw => ((hM z.2).2.2.2.2 w hw).1.continuousAt.continuousWithinAt)
    rw [← e]; exact k2
  have hD : ∀ᵐ z ∂Q.map Z, (Dt z).Good dWin := by
    refine AeFactor.ae_map_of_ae hZ₀.measurable_mk ?_
    filter_upwards [hZe, hF] with x x1 x2
    show (Dt (Z x)).Good dWin
    rw [hDt x x1]
    have h3 := hM (W x)
    exact dat_good (ch_ok x2) ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, fun w hw => (h3.2.2.2.2 w hw).neg⟩
  have key := rand_on (P := Q) hp hq (θ := θ) (U := dWin) (B₁ := B₁) (O₁ := O₁) (B₂ := B₂) (O₂ := O₂) (by rw [pD]; exact subset_rfl) hZ₀.measurable_mk hΦ₀.measurable_mk
    hG₀.measurable_mk (D := Dt) hK hD ?_ h1 hB hc₁ hl₁ hc₂ hl₂ ?_
  · filter_upwards [key, hZe, hΦe, hGe, hF] with x x0 x1 x2 x3 x4 hO
    have x0' := x0 (by show Ob (.proper (Dt (Z x)).V _) 0 B₂ O₂; rw [hDt x x1]; exact h2 _ _ hO)
    have e1 : Φ x = -(X x) := x2.symm
    have e2 : G x = restrictField O₂ (H x) := x3.symm
    have e3 : (Dt (Z x)).E = (dat (V x) (s x) (F x) 0).E := by rw [hDt x x1]; exact E_same (ch_ok x4) x4
    change On (Dt (Z x)).E (rayDecode (c₁ (restrictField O₁ (Φ x)))).tipLog (rayDecode (c₂ (G x))).tipLog _ _ at x0'
    rw [e3, show hΦ₀.mk _ x = Φ x from rfl, show hG₀.mk _ x = G x from rfl, e1, e2] at x0'
    exact x0'
  · filter_upwards [hZe, hΦe, hGe, hF, hX] with x x1 x2 x3 x4 x5 hO
    show G x = restrictField O₂ ((Dt (Z x)).image p (Φ x))
    rw [show G x = restrictField O₂ (H x) from x3.symm, show Φ x = -(X x) from x2.symm, x5, tm_same x4 (ch_ok x4)]
    have hO' : O₂ ≤ V x := by have := hO; change O₂ ≤ (Dt (Z x)).V at this; rw [hDt x x1] at this; exact this
    have h6 := dat_image (p := p) (m := fun w => -M (W x) w) (ch_ok x4) (H x)
    have h7 : pullAdd dWin (localCoord (F x)) (tm p (ch (V x)).2 (ch (V x)).1) (-(H x)) =
        pullAdd dWin (localCoord (ch (V x)).2) (tm p (ch (V x)).2 (ch (V x)).1) (-(H x)) :=
      N4_6FieldRead.pullAdd_congr_on _ (fun w hw => (same x4 (ch_ok x4)).2 (by rwa [pD] at hw)) fun _ _ => rfl
    rw [hDt x x1, ← N21_2Fin.restrict_restrict hO' le_top (H x), ← h6, h7]; rfl
  · intro v hv
    have hvD : Complex.exp v ∈ D := by
      rw [show D = Metric.ball (0:ℂ) 1 from rfl, mem_ball_zero_iff, Complex.norm_exp]; exact (Real.exp_lt_exp.2 hv).trans_eq Real.exp_zero
    obtain ⟨R, hR, hRe⟩ := N46_3Fin.exists_reads _ hvD
    refine AEMeasurable.congr (f := fun x => v + (R (V x)).2.2.1) ?_ ?_
    · exact aemeasurable_const.add ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hR))).comp_aemeasurable hV)
    · filter_upwards [hZe, hF] with x x1 x2
      show v + (R (V x)).2.2.1 = (Dt (Z x)).E v
      rw [hDt x x1, hRe _ _ _ (ch_ok x2)]; rfl

end IGBlueprint.Lib.N72_0Fin.Vis
