import MoT.S11PE
import MoT.S11PG
import MoT.Anc_11_3Def
import MoT.S11PF
import MoT.S11ZA

/-!
# 11.P1 and 11.P2: the zooms of `H` at the two accesses of the root (text Lemma 11.3, `13-roots.tex` 226 to 286)

The proof of 11.P2 is shorter than in the plan: condition on `y`. For almost every value `u` the conditional law of `H` off the bump is absolutely
continuous with respect to the field rooted at `u` (`cond_ac`: 11.Y and Campbell), so 11.P1 and 11.Za3 with two roots apply to this conditional law itself,
with its own density; then the total variation of the mixture is bounded by dominated convergence (`tv_mix`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist tvDist_triangle tvDist_map_le)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11P

open MoT.Anc MoT.Sk11

variable {γ w : ℝ} {σ : Test hWin}

/-- A small half-disk about a real point `x` with `|x + 1/2| ≥ 1/2` does not meet the bump. -/
theorem hd_off {x r : ℝ} (hx : 1 / 2 ≤ |x + 1 / 2|) (hr : r ≤ 1 / 4) : hd x r ≤ offBump := by
  intro z hz
  obtain ⟨h1, h2⟩ := mem_hd.1 hz
  have ho : IsOpen (H \ Metric.closedBall (-1 / 2 : ℂ) (1 / 10)) := hWin.isOpen.sdiff Metric.isClosed_closedBall
  show z ∈ interior (H \ Metric.closedBall (-1 / 2 : ℂ) (1 / 10))
  rw [ho.interior_eq]
  refine ⟨h2, fun hb => ?_⟩
  rw [mem_closedBall_iff_norm] at hb
  have h3 : ‖(x : ℂ) - (-1 / 2)‖ = |x + 1 / 2| := S11M2.dist_real x
  have h4 := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) z (-1 / 2)
  rw [norm_sub_rev (x : ℂ) z, h3] at h4
  linarith

/-- The field near two roots, read off the bump. -/
def two (γ u r : ℝ) (k : Fld offBump) : Fld (Anc.ballWin hWin r) × Fld (Anc.ballWin hWin r) :=
  (mv γ (-1) r (restrictField (hd (-1) r) k), mv γ u r (restrictField (hd u r) k))

theorem two_eq {u r : ℝ} (hu : 0 < u) (hr : r ≤ 1 / 4) (h : HField) :
    two γ u r (restrictField offBump h) = (near r (atRoot γ (-1) h), near r (atRoot γ u h)) := by
  have a1 : hd (-1) r ≤ offBump := hd_off (by norm_num) hr
  have a2 : hd u r ≤ offBump := hd_off (by rw [abs_of_pos (by linarith)]; linarith) hr
  unfold two
  rw [S03S2.rest_rest a1 S11M2.offBump_le, S03S2.rest_rest a2 S11M2.offBump_le, near_root, near_root]

theorem meas_two {u r : ℝ} (hu : 0 < u) (hr : r ≤ 1 / 4) : Measurable (two γ u r) :=
  ((measurable_mv γ (-1) r).comp (Lib.N2_3R.measurable_restrictField (hd_off (by norm_num) hr))).prodMk
    ((measurable_mv γ u r).comp (Lib.N2_3R.measurable_restrictField (hd_off (by rw [abs_of_pos (by linarith)]; linarith) hr)))

theorem meas_root (γ x : ℝ) : Measurable (atRoot γ x) := measurable_chg γ (S11S4.conf_add x)

/-- The bad events, where the scale is not yet below `r`, have small probability. -/
theorem bad_small (hγ : γ ∈ Ioo 0 2) {θ : ℝ} (hθ : θ < Q γ) (s : Side) {r : ℝ} (hr : 0 < r) {N : Measure HField} [IsProbabilityMeasure N]
    (hac : N.map (near r) ≪ (modelH θ).map (near r)) : Tendsto (fun b => N {h | r ≤ zoomScale γ (.len s) r b h}) atTop (𝓝 0) := by
  have := LQGMetric.standardBorelSpace_distOn (Anc.ballWin hWin r)
  exact S11ZA.small_events (S11ZG.measurable_near r) hac (fun b => S11ZA.saturated (S11ZG.measurable_near r)
    (measurableSet_le measurable_const (S11ZA.measurable_oneScale s r b)) fun h h' he hh => by
      show r ≤ zoomScale γ (.len s) r b h'
      rw [← S11ZA.zoomScale_near s r b he]; exact hh) ((S11ZA2.zoom_model hγ hθ s hr).1 r hr)

/-- The zoom read on radius `r`. -/
def zoomR2 (γ R b r u : ℝ) (h : HField) : Fld (Anc.ballWin hWin R) × Fld (Anc.ballWin hWin R) :=
  (near R (zoom γ (.len .left) r b (atRoot γ (-1) h)), near R (zoom γ (.len .right) r b (atRoot γ u h)))

theorem meas_zoomR2 (R b r u : ℝ) : Measurable (zoomR2 γ R b r u) :=
  ((S11ZA.measurable_one .left r R b).comp (meas_root γ (-1))).prodMk ((S11ZA.measurable_one .right r R b).comp (meas_root γ u))

theorem meas_pairZoom (R b : ℝ) : Measurable fun q : ℝ × HField => pairZoom γ R b q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × HField => atRoot γ (-1) q.2 := (meas_root γ (-1)).comp measurable_snd
  have h2 : Measurable fun q : ℝ × HField => atRoot γ q.1 q.2 := S11ZA.measurable_atRoot
  have hz : ∀ (s : Side) {ρ : ℝ × HField → ℝ} {k : ℝ × HField → HField}, Measurable ρ → Measurable k →
      Measurable fun q => near R (zoom γ (.len s) (ρ q) b (k q)) := fun s ρ k hρ hk =>
    (S11ZG.measurable_near R).comp (Measurable.comp (g := fun q : ℝ × ℝ × HField => zoom γ (.len s) q.1 q.2.1 q.2.2)
      (f := fun q => (ρ q, b, k q)) (S11ZA.measurable_zoom s) (hρ.prodMk (measurable_const.prodMk hk)))
  exact (hz .left measurable_const h1).prodMk (hz .right measurable_fst h2)

/-- The gauges of radius `1` and `u` give the same zooms as those of radius `r`, off the bad events. -/
theorem zoom_same {u r R b : ℝ} (hr1 : r < 1) (hru : r ≤ u) {k : HField} (H : EdgeRule γ hWin offTwo k)
    (h1 : zoomScale γ (.len .left) r b (atRoot γ (-1) k) < r) (h2 : zoomScale γ (.len .right) r b (atRoot γ u k) < r) :
    pairZoom γ R b u k = zoomR2 γ R b r u k := by
  have e1 := scale_two (ex_root H (-1) 1 fun t h0 ht => by
    have := (abs_lt.1 ht).2
    simp only [offTwo, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => h0 (by linarith), fun h => by linarith⟩) hr1.le hr1 .left h1
  have e2 := scale_two (ex_root H u u fun t h0 ht => by
    have := (abs_lt.1 ht).1
    simp only [offTwo, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => by linarith, fun h => by linarith⟩) hru hr1 .right h2
  unfold pairZoom zoomR2 zoom
  rw [e1, e2]

/-- Two roots: from families over `Fin 2` to pairs. -/
theorem zoom_two (hγ : γ ∈ Ioo 0 2) {N : Measure HField} [IsProbabilityMeasure N] {θ θ' u r : ℝ} (hθ : θ < Q γ) (hθ' : θ' < Q γ) (hr : 0 < r)
    (hac : (N.map fun k => (near r (atRoot γ (-1) k), near r (atRoot γ u k))) ≪ ((modelH θ).map (near r)).prod ((modelH θ').map (near r)))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun b => tvDist (N.map (zoomR2 γ R b r u)) (((unitWedge γ (γ ^ 2 + 2 - γ * θ) (.len .left)).map (near R)).prod
      ((unitWedge γ (γ ^ 2 + 2 - γ * θ') (.len .right)).map (near R)))) atTop (𝓝 0) := by
  set x : Fin 2 → ℝ := ![-1, u] with hx
  set t : Fin 2 → ℝ := ![θ, θ'] with ht
  set s : Fin 2 → Side := ![.left, .right] with hs
  have hU : ∀ (W : ℝ) (s : Side), IsProbabilityMeasure (unitWedge γ W (.len s)) := fun W s => by unfold unitWedge; infer_instance
  have hn := S11ZG.measurable_near (U := hWin) r
  set e := MeasurableEquiv.piFinTwo fun _ => Fld (Anc.ballWin hWin r) with he
  have m1 := measurePreserving_piFinTwo fun i : Fin 2 => (modelH (t i)).map (near r)
  have hpm : Measurable fun k => (near r (atRoot γ (-1) k), near r (atRoot γ u k)) :=
    (hn.comp (meas_root γ (-1))).prodMk (hn.comp (meas_root γ u))
  have hac' : (N.map fun k i => near r (atRoot γ (x i) k)) ≪ Measure.pi fun i => (modelH (t i)).map (near r) := by
    have h1 := hac.map e.symm.measurable
    have h2 : (((modelH θ).map (near r)).prod ((modelH θ').map (near r))).map e.symm = Measure.pi fun i => (modelH (t i)).map (near r) :=
      (m1.symm e).map_eq
    rw [h2, Measure.map_map e.symm.measurable hpm] at h1
    refine (Measure.absolutelyContinuous_of_eq (congrArg (fun f => N.map f) (funext fun k => ?_))).trans h1
    funext i
    fin_cases i <;> rfl
  have hz := S11ZA.zoom_roots hγ (P := N) (h := fun i => atRoot γ (x i)) (fun i => (meas_root γ (x i)).aemeasurable) (θ := t)
    (fun i => by fin_cases i; exacts [hθ, hθ']) s hr hac' R hR
  have m2 := measurePreserving_piFinTwo fun i : Fin 2 => (unitWedge γ (γ ^ 2 + 2 - γ * t i) (.len (s i))).map (near R)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) fun b => ?_
  set e' := MeasurableEquiv.piFinTwo fun _ => Fld (Anc.ballWin hWin R) with he'
  have hZm : Measurable fun (k : HField) (i : Fin 2) => near R (zoom γ (.len (s i)) r b (atRoot γ (x i) k)) :=
    measurable_pi_iff.2 fun i => (S11ZA.measurable_one (s i) r R b).comp (meas_root γ (x i))
  have h3 := tvDist_map_le (μ := N.map fun (k : HField) (i : Fin 2) => near R (zoom γ (.len (s i)) r b (atRoot γ (x i) k)))
    (ν := Measure.pi fun i => (unitWedge γ (γ ^ 2 + 2 - γ * t i) (.len (s i))).map (near R)) e'.measurable
  rw [m2.map_eq, Measure.map_map e'.measurable hZm] at h3
  exact h3

/-- **One value of the second access.** -/
theorem zoom_fixed (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (h0 : ∀ z, 0 ≤ σ z) (h1 : ∫ z, σ z = 1) (h4 : tsupport σ ⊆ {z : ℂ | 4 < z.im})
    {u : ℝ} (hu : 0 < u) {N : Measure HField} [IsProbabilityMeasure N]
    (hac : N.map (restrictField offBump) ≪ (lawS γ w σ).map fun k => seen γ σ (u, k)) (hE : ∀ᵐ k ∂N, EdgeRule γ hWin offTwo k) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun b => tvDist (N.map fun k => pairZoom γ R b u k)
      (((unitWedge γ w (.len .left)).map (near R)).prod ((unitWedge γ 2 (.len .right)).map (near R)))) atTop (𝓝 0) := by
  obtain ⟨r₀, hr₀, hloc⟩ := local_two (w := w) hγ h0 h1 h4 hu
  set r := min r₀ (min (1 / 4) u) with hrd
  have hr : 0 < r := lt_min hr₀ (lt_min (by norm_num) hu)
  have hr4 : r ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hru : r ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  have hα := (S11S4.insertions hγ hw).1
  have hγQ : γ < Q γ := by
    have h2 : 0 < γ := hγ.1
    have h3 : Q γ = 2 / γ + γ / 2 := rfl
    have h5 : γ / 2 < 2 / γ := by rw [div_lt_div_iff₀ two_pos h2]; nlinarith [hγ.2]
    rw [h3]; linarith
  have hn := S11ZG.measurable_near (U := hWin) r
  have hpm : Measurable fun k => (near r (atRoot γ (-1) k), near r (atRoot γ u k)) :=
    (hn.comp (meas_root γ (-1))).prodMk (hn.comp (meas_root γ u))
  have hpair : (N.map fun k => (near r (atRoot γ (-1) k), near r (atRoot γ u k))) ≪
      ((modelH (alphaS γ w)).map (near r)).prod ((modelH γ).map (near r)) := by
    have hsm : Measurable fun k : HField => seen γ σ (u, k) := (meas_seen γ σ).comp measurable_prodMk_left
    have h2 := hac.map (meas_two (γ := γ) hu hr4)
    rw [Measure.map_map (meas_two hu hr4) meas_off, Measure.map_map (meas_two hu hr4) hsm] at h2
    refine (Measure.absolutelyContinuous_of_eq (congrArg (fun f => N.map f) (funext fun k => ?_))).trans
      (h2.trans ((Measure.absolutelyContinuous_of_eq (congrArg (fun f => (lawS γ w σ).map f) (funext fun k => ?_))).trans
        (hloc r ⟨hr, min_le_left _ _⟩)))
    · exact (two_eq hu hr4 k).symm
    · exact two_eq hu hr4 _
  have hz := zoom_two hγ hα hγQ hr hpair hR
  have hγ0 := hγ.1.ne'
  rw [show γ ^ 2 + 2 - γ * alphaS γ w = w by unfold alphaS; field_simp; ring, show γ ^ 2 + 2 - γ * γ = 2 by ring] at hz
  -- the bad events
  have b1 := bad_small hγ hα .left hr (N := N.map (atRoot γ (-1))) (by
    have h2 := hpair.map measurable_fst
    rw [Measure.map_map measurable_fst hpm, Measure.map_fst_prod, measure_univ, one_smul] at h2
    rw [Measure.map_map hn (meas_root γ (-1))]; exact h2)
  have b2 := bad_small hγ hγQ .right hr (N := N.map (atRoot γ u)) (by
    have h2 := hpair.map measurable_snd
    rw [Measure.map_map measurable_snd hpm, Measure.map_snd_prod, measure_univ, one_smul] at h2
    rw [Measure.map_map hn (meas_root γ u)]; exact h2)
  have hsum := (b1.add b2).add hz
  simp only [add_zero] at hsum
  have hU : ∀ (W : ℝ) (s : Side), IsProbabilityMeasure (unitWedge γ W (.len s)) := fun W s => by unfold unitWedge; infer_instance
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun b => ?_
  have hpz : Measurable fun k => pairZoom γ R b u k :=
    Measurable.comp (g := fun q : ℝ × HField => pairZoom γ R b q.1 q.2) (f := fun k => (u, k)) (meas_pairZoom R b) measurable_prodMk_left
  have hS : ∀ s : Side, MeasurableSet {h : HField | r ≤ zoomScale γ (.len s) r b h} := fun s =>
    measurableSet_le measurable_const (S11ZA.measurable_oneScale s r b)
  refine (tvDist_triangle (ν := N.map (zoomR2 γ R b r u))).trans (add_le_add ?_ le_rfl)
  refine (QuantumZipper.D3Plus.tvDist_map_le_of_ae_eq_off hpz.aemeasurable (meas_zoomR2 R b r u).aemeasurable
    ((atRoot γ (-1) ⁻¹' {h | r ≤ zoomScale γ (.len .left) r b h}) ∪ (atRoot γ u ⁻¹' {h | r ≤ zoomScale γ (.len .right) r b h})) ?_).trans ?_
  · filter_upwards [hE] with k hk hb
    rw [mem_union, not_or] at hb
    exact zoom_same (by linarith) hru hk (not_le.1 hb.1) (not_le.1 hb.2)
  · rw [Measure.map_apply (meas_root γ (-1)) (hS _), Measure.map_apply (meas_root γ u) (hS _)]
    exact measure_union_le _ _

/-- **11.P2.** -/
theorem pair_zoom : ∀ {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, 0 < y ω ∧ bdry (slitMap (S ω)) (y ω) = 0),
    ∀ R > 0, Tendsto (fun b => QuantumZipper.TV.tvDist (P.map fun ω => pairZoom γ R b (y ω) (fieldS γ w σ (S ω) (G ω)))
      (((unitWedge γ w (.len .left)).map (near R)).prod ((unitWedge γ 2 (.len .right)).map (near R)))) atTop (𝓝 0) := by
  intro γ w Ω _ P S G σ hγ hw hS y hy R hR
  have hP := hS.field.prob
  have hym := (S11M2.law_access hγ hw hS hy).1
  have hX := (MoT.S11S1.prezip_law_aux hγ hw hS).2.2
  set X := fun ω => fieldS γ w σ (S ω) (G ω) with hXd
  set κ := condDistrib X y P with hκ
  have hj : (P.map y) ⊗ₘ κ = P.map fun ω => (y ω, X ω) := compProd_map_condDistrib hym hX.1
  have hU : ∀ (W : ℝ) (s : Side), IsProbabilityMeasure (unitWedge γ W (.len s)) := fun W s => by unfold unitWedge; infer_instance
  have hpos : ∀ᵐ u ∂(P.map y), 0 < u := (ae_map_iff hym measurableSet_Ioi).2 (hy.mono fun ω h => h.1)
  have hrule : ∀ᵐ u ∂(P.map y), ∀ᵐ k ∂κ u, EdgeRule γ hWin offTwo k := by
    obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 (rule_lawS (w := w) hγ hS.mass))
    have h2 : ∀ᵐ ω ∂P, X ω ∉ M := by
      have h3 : ∀ᵐ k ∂lawS γ w σ, k ∉ M := measure_eq_zero_iff_ae_notMem.1 hM0
      rw [← hX.2] at h3
      exact ae_of_ae_map hX.1 h3
    have h4 : ∀ᵐ q ∂((P.map y) ⊗ₘ κ), q.2 ∉ M := by
      rw [hj]
      exact (ae_map_iff (hym.prodMk hX.1) (measurable_snd hMm.compl)).2 h2
    filter_upwards [Measure.ae_ae_of_ae_compProd h4] with u hu
    filter_upwards [hu] with k hk
    by_contra hn
    exact hk (hM hn)
  refine tendsto_of_seq_tendsto fun b hb => ?_
  have h5 := tv_mix (ν := P.map y) (κ := κ) (W := ((unitWedge γ w (.len .left)).map (near R)).prod ((unitWedge γ 2 (.len .right)).map (near R)))
    (g := fun n q => pairZoom γ R (b n) q.1 q.2) (fun n => meas_pairZoom R (b n)) (by
      filter_upwards [cond_ac hγ hw hS hy, hpos, hrule] with u hac hu hr
      exact (zoom_fixed hγ hw hS.nonneg hS.mass hS.high hu hac hr hR).comp hb)
  refine h5.congr fun n => ?_
  rw [hj, AEMeasurable.map_map_of_aemeasurable (meas_pairZoom R (b n)).aemeasurable (hym.prodMk hX.1)]
  rfl

end MoT.S11P
