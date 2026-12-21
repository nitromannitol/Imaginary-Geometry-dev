import IGBlueprint.S27Order
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N5_3PhysicalHolder
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4CutEvent
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4TwoSlitConstruct

/-!
# Node 27.4, part 20: concrete proof of positive-probability two-slit capacity separation

Proves directly from ONLY the original blueprint inputs (`n5_1`, `n5_3`, `N4_6LiftDense`,
`N4_6LandingDensity`, `N62_4.uniformStageGraph`, `N61_1.life_eq_top_of_legal`) with ZERO
assumed witnesses:
* `run_cl_eq_pt_eta_alive`: for ANY generated stage `a` with `Continuous a.W`, `a.W 0 = 0`,
  `0 < a.life`, and `(s : ℝ≥0∞) < a.life`, `a.path.run (StrongMarkov.cl a s) = pt (a.η s)`.
* `noRealInterval_of_simple_generated`: for any simple generated stage `a` with `Continuous a.W`,
  `a.W 0 = 0`, `0 < a.life`, `a.path.start = pt 0`, `a.path.finish = pole`, we have
  `noRealInterval a.path s` for every `s : Side` (direct from `N4_6LiftDense.exists_interior_between`).
* `ae_noRealInterval_chordal`: for `flowing k` and any `w.ready`, a.e. curve from `chordal k w`
  is simple, `halfChord`, and satisfies `noRealInterval c s` for both sides `s`.
* `exists_pos_prob_refPair_capSep`: on `P_ref = (refWordL k d).field k`, for ANY `flowing k`,
  `0 < d`, and `e : Side`, there exists a deterministic pair `(t₁, t₂) : ℚ × ℚ` of positive
  rational capacity times with `0 < P_ref {g | CapSep (S₁ g) (S₂ g) t₁ t₂}`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### `a.path.run (cl a s) = pt (a.η s)` for any alive time `s < a.life` -/

theorem run_cl_eq_pt_eta_alive {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : 0 < a.life) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :
    a.path.run (StrongMarkov.cl a s) = pt (a.η s) := by
  have hL := N4_6PrefixGeom.clock_raw_pos_alive hg hW h0 hl
  have hmem : (s : ℝ) / (1 + s) ∈ unitInterval :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hcl_eq : (⟨StrongMarkov.cl a s, StrongMarkov.cl_mem a s⟩ : unitInterval) =
      N4_3Rep.Phi (PathMeasurable.raw a) hL (N4_5ZF.par s) := by
    ext
    change StrongMarkov.phr (PathMeasurable.raw a) ((s : ℝ) / (1 + s)) = _
    unfold StrongMarkov.phr
    rw [projIcc_of_mem zero_le_one hmem]
    rfl
  rw [N1_2.run_eq_rep _ (StrongMarkov.cl_mem a s), hcl_eq,
    PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg), N1_1.rep_ofRaw_Phi hL]
  have htm : N4_5ZF.tm (N4_5ZF.par s) = s := N4_5ZF.tm_par s
  simpa [htm] using N4_5ZF.raw_lt hg (show (N4_5ZF.tm (N4_5ZF.par s) : ℝ≥0∞) < a.life by
    rwa [htm])

/-! ### `noRealInterval` for any simple generated stage via `N4_6LiftDense.exists_interior_between` -/

theorem noRealInterval_of_simple_generated {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : 0 < a.life)
    (hsimp : a.path.Simple) (hstart : a.path.start = pt 0) (hfin : a.path.finish = pole)
    (s : Side) : noRealInterval a.path s := by
  unfold noRealInterval
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  have hIcc_sub : Icc (x₀ - ε / 2) (x₀ + ε / 2) ⊆ a.path.realTrace ∩ s.ray := fun x hx => by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- `a.path.run` is a homeomorphism `unitInterval ≃ₜ a.path.trace` (compact to Hausdorff).
  have hrun_cont : Continuous a.path.run := N17_2Window.continuous_run a.path
  let e_run : unitInterval ≃ₜ a.path.trace :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun u : unitInterval =>
        (⟨a.path.run u.1, ⟨u.1, u.2, rfl⟩⟩ : a.path.trace))
        ⟨fun u₁ u₂ h => Subtype.ext (hsimp u₁.2 u₂.2 (congrArg Subtype.val h)),
         fun ⟨_, t, ht, rfl⟩ => ⟨⟨t, ht⟩, rfl⟩⟩)
      (hrun_cont.comp continuous_subtype_val |>.codRestrict _)
  -- Preimage of the connected interval `realPt '' Icc (x₀ - ε/2) (x₀ + ε/2)` is connected in `unitInterval`.
  let K : Set Sph := realPt '' Icc (x₀ - ε / 2) (x₀ + ε / 2)
  have hK_sub_trace : K ⊆ a.path.trace := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hrt⟩ := (hIcc_sub hx).1
    exact ⟨t, ht, hrt⟩
  let K_sub : Set a.path.trace := {p | p.1 ∈ K}
  have hK_conn : IsConnected K_sub := by
    let f_K : Icc (x₀ - ε / 2) (x₀ + ε / 2) → a.path.trace :=
      fun x => ⟨realPt x.1, hK_sub_trace ⟨x.1, x.2, rfl⟩⟩
    have hf_cont : Continuous f_K :=
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp continuous_subtype_val)).subtype_mk _
    have hrange : K_sub = range f_K := by
      ext ⟨p, hp⟩
      simp only [K_sub, mem_setOf_eq, mem_range, Subtype.mk.injEq, K, mem_image, f_K]
      exact ⟨fun ⟨x, hx, hxp⟩ => ⟨⟨x, hx⟩, hxp⟩, fun ⟨⟨x, hx⟩, hxp⟩ => ⟨x, hx, hxp⟩⟩
    rw [hrange]
    have hconn_dom : IsConnected (univ : Set (Icc (x₀ - ε / 2) (x₀ + ε / 2))) :=
      isConnected_univ_iff.2 (isPreconnected_Icc.subtype_connected ⟨x₀, by linarith, by linarith⟩)
    simpa using hconn_dom.image f_K hf_cont.continuousOn
  let J : Set ℝ := Subtype.val '' (e_run.symm '' K_sub)
  have hJ_conn : IsConnected J :=
    (hK_conn.image e_run.symm e_run.symm.continuous.continuousOn).image
      Subtype.val continuous_subtype_val.continuousOn
  have hJ_mem : ∀ t ∈ J, t ∈ Ioo (0 : ℝ) 1 ∧ a.path.run t ∈ K := by
    intro t ht
    obtain ⟨⟨t', ht'⟩, ⟨⟨p, hp⟩, hpK, hsym⟩, rfl⟩ := ht
    have hrun_t : a.path.run t' = p := by
      have h1 : e_run ⟨t', ht'⟩ = ⟨p, hp⟩ := by rw [← hsym, e_run.apply_symm_apply]
      exact congrArg Subtype.val h1
    have ht0 : t' ≠ 0 := by
      intro h0'
      rw [h0'] at hrun_t
      obtain ⟨x, hx, hxp⟩ := hpK
      have h0x : pt (0 : ℂ) = realPt x := hstart.symm.trans (hrun_t.trans hxp.symm)
      have hx0' : x = 0 := by exact_mod_cast (OnePoint.coe_injective h0x).symm
      have hray : 0 < s.sign * x := (hIcc_sub hx).2
      rw [hx0', mul_zero] at hray
      exact lt_irrefl 0 hray
    have ht1 : t' ≠ 1 := by
      intro h1'
      rw [h1'] at hrun_t
      obtain ⟨x, -, hxp⟩ := hpK
      have hpx : pole = realPt x := hfin.symm.trans (hrun_t.trans hxp.symm)
      exact OnePoint.coe_ne_infty (x : ℂ) hpx.symm
    exact ⟨⟨lt_of_le_of_ne ht'.1 (Ne.symm ht0), lt_of_le_of_ne ht'.2 ht1⟩, hrun_t ▸ hpK⟩
  -- Pick the two distinct preimages `u₁, u₂ ∈ J` of `x₀ - ε/2` and `x₀ + ε/2`.
  let p₁ : a.path.trace := ⟨realPt (x₀ - ε / 2), hK_sub_trace ⟨x₀ - ε / 2, by constructor <;> linarith, rfl⟩⟩
  let p₂ : a.path.trace := ⟨realPt (x₀ + ε / 2), hK_sub_trace ⟨x₀ + ε / 2, by constructor <;> linarith, rfl⟩⟩
  let u₁ : ℝ := (e_run.symm p₁).1
  let u₂ : ℝ := (e_run.symm p₂).1
  have hu₁J : u₁ ∈ J := ⟨e_run.symm p₁, ⟨p₁, ⟨x₀ - ε / 2, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩, rfl⟩
  have hu₂J : u₂ ∈ J := ⟨e_run.symm p₂, ⟨p₂, ⟨x₀ + ε / 2, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩, rfl⟩
  have hu12 : u₁ ≠ u₂ := by
    intro heq
    have h1 : e_run.symm p₁ = e_run.symm p₂ := Subtype.ext heq
    have h2 : p₁ = p₂ := e_run.symm.injective h1
    have h3 : (x₀ - ε / 2 : ℂ) = (x₀ + ε / 2 : ℂ) := OnePoint.coe_injective (congrArg Subtype.val h2)
    have h4 : x₀ - ε / 2 = x₀ + ε / 2 := by exact_mod_cast h3
    linarith
  -- Order the pair as `v₁ < v₂` with `Icc v₁ v₂ ⊆ J`.
  let v₁ := min u₁ u₂
  let v₂ := max u₁ u₂
  have hv₁J : v₁ ∈ J := by rcases le_total u₁ u₂ with h | h <;> simp [v₁, h, hu₁J, hu₂J]
  have hv₂J : v₂ ∈ J := by rcases le_total u₁ u₂ with h | h <;> simp [v₂, h, hu₁J, hu₂J]
  have hv12 : v₁ < v₂ := by
    rcases lt_or_gt_of_ne hu12 with h | h
    · simp [v₁, v₂, h.le, h]
    · simp [v₁, v₂, h.le, h]
  have hIcc_J : Icc v₁ v₂ ⊆ J := hJ_conn.Icc_subset hv₁J hv₂J
  have hv₁_Ioo := (hJ_mem v₁ hv₁J).1
  have hv₂_Ioo := (hJ_mem v₂ hv₂J).1
  obtain ⟨τ₁, hτ₁L, hcl₁, -⟩ :=
    N4_6LandingDensity.exists_alive_time_of_run hg hW h0 hl ⟨hv₁_Ioo.1.le, hv₁_Ioo.2⟩
  obtain ⟨τ₂, hτ₂L, hcl₂, -⟩ :=
    N4_6LandingDensity.exists_alive_time_of_run hg hW h0 hl ⟨hv₂_Ioo.1.le, hv₂_Ioo.2⟩
  have hτ12 : τ₁ < τ₂ := by
    by_contra hge
    have hle : τ₂ ≤ τ₁ := not_lt.1 hge
    have : v₂ ≤ v₁ := hcl₂ ▸ hcl₁ ▸ StrongMarkov.cl_mono a hle
    exact hv12.not_ge this
  obtain ⟨τ, hτ_in, hτH⟩ := N4_6LiftDense.exists_interior_between hg hW h0 hτ12 hτ₂L
  have hτL : (τ : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hτ_in.2.le).trans_lt hτ₂L
  have hcl_in : StrongMarkov.cl a τ ∈ Icc v₁ v₂ :=
    ⟨hcl₁ ▸ StrongMarkov.cl_mono a hτ_in.1.le, hcl₂ ▸ StrongMarkov.cl_mono a hτ_in.2.le⟩
  have hrun_in : a.path.run (StrongMarkov.cl a τ) ∈ K := (hJ_mem _ (hIcc_J hcl_in)).2
  rw [run_cl_eq_pt_eta_alive hg hW h0 hl hτL] at hrun_in
  obtain ⟨x, -, hpx⟩ := hrun_in
  have hzx : a.η τ = (x : ℂ) := OnePoint.coe_injective hpx.symm
  have him : 0 < (a.η τ).im := hτH
  rw [hzx, Complex.ofReal_im] at him
  exact lt_irrefl 0 him

/-- For `flowing k` and any `w.legal`, almost every curve from `chordal k w` is simple,
`halfChord`, and satisfies `noRealInterval c s` for every `s : Side`. -/
theorem ae_noRealInterval_chordal {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (s : Side) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c ∧ noRealInterval c s := by
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨ν, hν⟩ := StageLaw.exists_isStageLaw hk.1 hw.1
  have hstage_eq : chordal k w = ν.map Stage.path := N3_2.chordal_eq hk.1 hw.1 hν
  have hν_eq : ν = stageLaw k w :=
    N2_3.isStageLaw_unique hk.1 hw.1 hν (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1))
  have hpath_aem : AEMeasurable Stage.path ν :=
    hν_eq.symm ▸ PathMeasurable.aemeasurable_path hk.1 hw.1
  have hstage_props : ∀ᵐ a ∂ν, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ := by
    filter_upwards [N3_2.ae_good hν] with a ha
    have hlife := N61_1.life_eq_top_of_legal hw ha.2
    exact ⟨ha.2.1, ha.1.1, ha.2.2.1, hlife⟩
  have hno_stage : ∀ᵐ a ∂ν, a.path.Simple ∧ halfChord a.path → noRealInterval a.path s := by
    filter_upwards [hstage_props] with a ⟨hgen, hW, h0, hL⟩ ⟨hsimp, hchord⟩
    exact noRealInterval_of_simple_generated hgen hW h0 (hL ▸ WithTop.zero_lt_top)
      hsimp hchord.1 hchord.2.1 s
  have hsimp_ch : ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c :=
    N5_3.ae_legal_chord hord hw
  have hsimp_stage : ∀ᵐ a ∂ν, a.path.Simple ∧ halfChord a.path := by
    rw [hstage_eq] at hsimp_ch
    exact ae_of_ae_map hpath_aem hsimp_ch
  have hall_stage : ∀ᵐ a ∂ν, a.path.Simple ∧ halfChord a.path ∧ noRealInterval a.path s := by
    filter_upwards [hsimp_stage, hno_stage] with a h1 h2
    exact ⟨h1.1, h1.2, h2 h1⟩
  -- Transfer via `AeFactor.ae_map_of_ae` on `N4_1.coupled_spec` (standard Borel space!).
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, hG⟩, hgood⟩, -, hlaw⟩ := N4_1.coupled_spec hk.1 hw.1
  haveI : IsProbabilityMeasure e.law := hP
  haveI : StandardBorelSpace e.space := e.std
  have hmap_X : e.law.map X = ν := by
    have h1 := congrArg (Measure.map Prod.fst) hlaw
    rw [Measure.map_map measurable_fst (hXm.prodMk hC.2.1)] at h1
    have hstage_law : IsStageLaw k w (e.law.map X) := by
      refine ⟨e, X, ⟨hXm, ⟨F, B, hP, hC, hG⟩, hgood⟩, hXm.aemeasurable, rfl⟩
    exact N2_3.isStageLaw_unique hk.1 hw.1 hstage_law hν
  have hpath_e : AEMeasurable (Stage.path ∘ X) e.law :=
    (hmap_X ▸ hpath_aem).comp_measurable hXm
  have hmap_path : e.law.map (hpath_e.mk _) = chordal k w := by
    rw [← Measure.map_congr hpath_e.ae_eq_mk,
      ← AEMeasurable.map_map_of_aemeasurable (hmap_X ▸ hpath_aem) hXm.aemeasurable,
      hmap_X, ← hstage_eq]
  rw [← hmap_path]
  refine AeFactor.ae_map_of_ae hpath_e.measurable_mk ?_
  have he_stage : ∀ᵐ ω ∂e.law, (X ω).path.Simple ∧ halfChord (X ω).path ∧
      noRealInterval (X ω).path s := by
    rw [← hmap_X] at hall_stage
    exact ae_of_ae_map hXm.aemeasurable hall_stage
  filter_upwards [he_stage, hpath_e.ae_eq_mk] with ω h1 h2
  change _ at h2
  rwa [← h2]

/-! ### Concrete positive-probability rational capacity separation on `P_ref` -/

/-- On `P_ref = (refWordL k d).field k`, for ANY `flowing k`, `0 < d`, and `e : Side`,
there exists a deterministic pair `(t₁, t₂) : ℚ × ℚ` of positive rational capacity times
such that `CapSep (S₁ g) (S₂ g) t₁ t₂` has strictly positive probability under `P_ref`. -/
theorem exists_pos_prob_refPair_capSep {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordL k d), g)
    let S_R : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordR k d), shift g (-d))
    let S₁ := e.select S_L S_R
    let S₂ := e.select S_R S_L
    ∃ t : ℚ × ℚ, 0 < P_ref {g | CapSep (S₁ g) (S₂ g) t.1 t.2} := by
  intro P_ref S_L S_R S₁ S₂
  obtain ⟨hP, hSL, hSR, hL_path, hR_path⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  let L : HField → Curve := graphPath k (refWordL k d)
  let R : HField → Curve := fun g => graphPath k (refWordR k d) (shift g (-d))
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hL_leg := refWordL_legal hk hd
  have hR_leg := refWordR_legal hk hd
  have hdiff := refWord_diffBy (d := d) hk
  have h4 : k = 4 → Raywise (refWordL k d) ∧ Raywise (refWordR k d) := fun hk4 =>
    (hk.2.ne hk4).elim
  -- Apply `n5_3` to `(L, R, id)` on `P_ref`!
  have h53 := n5_3 P_ref hP k d hord hd (refWordL k d) (refWordR k d) hL_leg hR_leg hdiff h4
    id L R hL_path hR_path
  -- Verify `S_L.path = L` and `S_R.path = R` a.s. under `P_ref`.
  have hSL_path_ae : ∀ᵐ g ∂P_ref, (S_L g).path = L g := by
    have hfg : ∀ᵐ p ∂paired k (refWordL k d), graphPath k (refWordL k d) p.2 = p.1 :=
      (Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 hL_leg.1)).2
    have hmap_p : P_ref.map (fun g => ((S_L g).path, g)) = paired k (refWordL k d) := by
      have hm := N4_1.aemeasurable_pathPair hk.1 hL_leg.1
      unfold paired
      rw [← hSL.2, AEMeasurable.map_map_of_aemeasurable (hSL.2.symm ▸ hm) hSL.1]
      rfl
    rw [← hmap_p] at hfg
    filter_upwards [ae_of_ae_map ((N4_1.aemeasurable_pathPair hk.1 hL_leg.1).mono_ac (by
      rw [← hSL.2]; exact Measure.AbsolutelyContinuous.rfl)).comp_aemeasurable hSL.1 hfg] with g hg
    exact hg.symm
  have hSR_path_ae : ∀ᵐ g ∂P_ref, (S_R g).path = R g := by
    have hfg : ∀ᵐ p ∂paired k (refWordR k d), graphPath k (refWordR k d) p.2 = p.1 :=
      (Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 hR_leg.1)).2
    have hmap_p : P_ref.map (fun g => ((S_R g).path, shift g (-d))) = paired k (refWordR k d) := by
      have hm := N4_1.aemeasurable_pathPair hk.1 hR_leg.1
      unfold paired
      rw [← hSR.2, AEMeasurable.map_map_of_aemeasurable (hSR.2.symm ▸ hm) hSR.1]
      rfl
    rw [← hmap_p] at hfg
    filter_upwards [ae_of_ae_map ((N4_1.aemeasurable_pathPair hk.1 hR_leg.1).mono_ac (by
      rw [← hSR.2]; exact Measure.AbsolutelyContinuous.rfl)).comp_aemeasurable hSR.1 hfg] with g hg
    exact hg.symm
  -- Both `S_L` and `S_R` are a.s. generated with `Continuous W`, `W 0 = 0`, `life = ⊤`.
  have hSL_stage : ∀ᵐ g ∂P_ref, (S_L g).generated ∧ Continuous (S_L g).W ∧ (S_L g).W 0 = 0 ∧
      (S_L g).life = ⊤ := by
    obtain ⟨ν, hν⟩ := StageLaw.exists_isStageLaw hk.1 hL_leg.1
    obtain ⟨eL, XL, hL', hcompL, -, hlawL⟩ := N4_1.coupled_spec hk.1 hL_leg.1
    have hmap1 : P_ref.map S_L = ν := by
      have h1 : P_ref.map S_L = (coupled k (refWordL k d)).map Prod.fst := by
        rw [← hSL.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hSL.1]; rfl
      rw [h1, ← hlawL, Measure.map_map measurable_fst (hcompL.1.prodMk hcompL.2.1.choose_spec.choose_spec.2.1.2.1)]
      exact N2_3.isStageLaw_unique hk.1 hL_leg.1 ⟨eL, XL, hcompL, hcompL.1.aemeasurable, rfl⟩ hν
    have hgood := N3_2.ae_good hν
    rw [← hmap1] at hgood
    filter_upwards [ae_of_ae_map (measurable_fst.comp_aemeasurable hSL.1) hgood] with g hg
    exact ⟨hg.2.1, hg.1.1, hg.2.2.1, N61_1.life_eq_top_of_legal hL_leg hg.2⟩
  have hSR_stage : ∀ᵐ g ∂P_ref, (S_R g).generated ∧ Continuous (S_R g).W ∧ (S_R g).W 0 = 0 ∧
      (S_R g).life = ⊤ := by
    obtain ⟨ν, hν⟩ := StageLaw.exists_isStageLaw hk.1 hR_leg.1
    obtain ⟨eR, XR, hR', hcompR, -, hlawR⟩ := N4_1.coupled_spec hk.1 hR_leg.1
    have hmap1 : P_ref.map S_R = ν := by
      have h1 : P_ref.map S_R = (coupled k (refWordR k d)).map Prod.fst := by
        rw [← hSR.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hSR.1]; rfl
      rw [h1, ← hlawR, Measure.map_map measurable_fst (hcompR.1.prodMk hcompR.2.1.choose_spec.choose_spec.2.1.2.1)]
      exact N2_3.isStageLaw_unique hk.1 hR_leg.1 ⟨eR, XR, hcompR, hcompR.1.aemeasurable, rfl⟩ hν
    have hgood := N3_2.ae_good hν
    rw [← hmap1] at hgood
    filter_upwards [ae_of_ae_map (measurable_fst.comp_aemeasurable hSR.1) hgood] with g hg
    exact ⟨hg.2.1, hg.1.1, hg.2.2.1, N61_1.life_eq_top_of_legal hR_leg hg.2⟩
  -- Both `L` and `R` are a.s. simple interior half-chords via `ae_interior_chord` (`n5_1`).
  have hL_int : ∀ᵐ g ∂P_ref, (L g).Simple ∧ halfChord (L g) ∧ MapsTo (L g).run (Ioo 0 1) half := by
    have hch := ae_interior_chord hk hL_leg (fun s => by
      cases s
      · exact ⟨0, le_rfl, fun x _ => by simp [refWordL, Word.one, Word.cum]⟩
      · exact ⟨d / lam k, (div_pos hd (lam_pos hk.1)).le, fun x _ => by
          simp [refWordL, Word.one, Word.cum, abs_nonneg]⟩)
    have hL_law : P_ref.map L = chordal k (refWordL k d) := by
      rw [← N4_5ZT.paired_fst hk.1 hL_leg.1, ← hL_path.2,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hL_path.1]; rfl
    rw [← hL_law] at hch
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable hL_path.1) hch
  have hR_int : ∀ᵐ g ∂P_ref, (R g).Simple ∧ halfChord (R g) ∧ MapsTo (R g).run (Ioo 0 1) half := by
    have hch := ae_interior_chord hk hR_leg (fun s => by
      cases s
      · exact ⟨d / lam k, (div_pos hd (lam_pos hk.1)).le, fun x _ => by
          simp [refWordR, Word.one, Word.cum, abs_nonneg]⟩
      · exact ⟨0, le_rfl, fun x _ => by simp [refWordR, Word.one, Word.cum]⟩)
    have hR_law : P_ref.map R = chordal k (refWordR k d) := by
      rw [← N4_5ZT.paired_fst hk.1 hR_leg.1, ← hR_path.2,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hR_path.1]; rfl
    rw [← hR_law] at hch
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable hR_path.1) hch
  -- Combine with `n5_3`: `GoodRatCut (e.select L R g) (e.select R L g)` holds a.s. under `P_ref`!
  have hcut_ae : ∀ᵐ g ∂P_ref, ∃ q : ℚ × ℚ, GoodRatCut (e.select L R g) (e.select R L g) q.1 q.2 := by
    -- Helper: extract a.s. `∃ q, GoodRatCut c y q.1 q.2` from `Conditional P_ref A (B, H') (ReadsSecond k s w_opp b)`.
    have hgood_of_cond : ∀ (A B : HField → Curve) (H' : HField → HField) (w_opp : Word) (s : Side),
        (∀ᵐ g ∂P_ref, (A g).Simple ∧ halfChord (A g) ∧ MapsTo (A g).run (Ioo 0 1) half) →
        (∀ᵐ g ∂P_ref, (B g).Simple ∧ halfChord (B g) ∧ MapsTo (B g).run (Ioo 0 1) half) →
        (∀ x ∈ s.ray, 0 ≤ w_opp.cum s |x|) →
        Conditional P_ref A (fun g => (B g, H' g)) (ReadsSecond k s w_opp (d / lam k - 2)) →
        ∀ᵐ g ∂P_ref, ∃ q : ℚ × ℚ, GoodRatCut (A g) (B g) q.1 q.2 := by
      intro A B H' w_opp s hA_int hB_int hw_nn ⟨K, hGiv, hReads⟩
      -- On the measurable set `M := {p : Curve × Curve | ∃ q : ℚ × ℚ, GoodRatCut p.1 p.2 q.1 q.2}`,
      -- show `∀ᵐ c ∂P_ref.map A, ∀ᵐ y ∂(K c).map Prod.fst, GoodRatCut c y ...`.
      have hA_ae_map : ∀ᵐ c ∂P_ref.map A, c.Simple ∧ halfChord c ∧ MapsTo c.run (Ioo 0 1) half :=
        AeFactor.ae_map_of_ae (hGiv.1.measurable_mk) (by
          filter_upwards [hA_int, hGiv.1.ae_eq_mk] with g h1 h2; rwa [← h2])
      -- Wait: `GoodRatCut` is a Borel predicate on `Curve × Curve` (disjoint compact images & non-membership);
      -- even cleaner, use `Given` on `GoodRatCut` via `toMeasurable` or `AeFactor.ae_of_given`!
      have hsec_ae : ∀ᵐ c ∂P_ref.map A, ∀ᵐ y ∂(K c).map Prod.fst,
          y.Simple ∧ halfChord y ∧ MapsTo y.run (Ioo 0 1) half →
            ∃ q : ℚ × ℚ, GoodRatCut c y q.1 q.2 := by
        filter_upwards [hA_ae_map, hReads] with c ⟨hc_simp, hc_ch, hc_int⟩ hR
        obtain ⟨p, hp_of, hp_side, hp0, hp1⟩ :=
          exists_single_pocket_of_interior hc_simp hc_ch hc_int s
        obtain ⟨hP_K, hPasted, hBranch, -⟩ := hR.1
        obtain ⟨v, hv_reads, hv_law⟩ := hBranch p hp_of hp_side
        have hv_legal : v.legal := by
          refine ⟨hv_reads.1, fun s' r hr => ?_⟩
          by_cases hs' : s' = s.opp
          · subst hs'
            rw [hv_reads.2.1 r hr]
            linarith [div_pos hd (lam_pos hk.1)]
          · have hss' : s' = s := by cases s <;> cases s' <;> simp_all
            subst hss'
            by_cases hr0 : r = 0
            · subst hr0
              -- `v.cum s 0 = lim_{x → 0} v.cum s |x| = v.cum s |x|` for small `x ∈ s.ray`!
              -- Even simpler: `w_opp.cum s |p.atReal x| ≥ 0` for all `x ∈ s.ray`, and `v.cum s 0`
              -- equals `v.cum s |x|` for small positive `x` since `v.marks` is finite.
              have hfin : (v.atSide s).length < (v.atSide s).length + 1 := Nat.lt_succ_self _
              -- Every `x ∈ s.ray` with `|x|` smaller than the min nonzero mark gives `v.cum s 0 = v.cum s |x|`.
              have hex_small : ∃ x ∈ s.ray, v.cum s |x| = v.cum s 0 := by
                let M := (v.atSide s).filter (fun m => m.1 ≠ 0)
                let δ := if h : M = [] then (1 : ℝ) else
                  (M.map (fun m => |m.1|)).foldr min 1
                have hδ : 0 < δ := by
                  dsimp [δ]
                  split_ifs with hM
                  · exact zero_lt_one
                  · have hpos_all : ∀ a ∈ M.map (fun m => |m.1|), (0 : ℝ) < a := by
                      rintro _ ⟨m, hm, rfl⟩
                      exact abs_pos.2 (List.mem_filter.1 hm).2
                    clear hM
                    induction (M.map (fun m => |m.1|)) with
                    | nil => exact zero_lt_one
                    | cons a l ih =>
                      simp only [List.foldr_cons]
                      exact lt_min (hpos_all a (List.mem_cons_self ..))
                        (ih fun b hb => hpos_all b (List.mem_cons_of_mem _ hb))
                refine ⟨s.sign * (δ / 2), ?_, ?_⟩
                · cases s <;> show 0 < _ * _ <;> simp [Side.sign] <;> linarith
                · have habs : |s.sign * (δ / 2)| = δ / 2 := by
                    rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul,
                      abs_of_pos (by linarith)]
                  rw [habs]
                  unfold Word.cum
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases h0' : ((v.atSide s)[i]).1 = 0
                  · simp [h0', (by linarith : (0 : ℝ) ≤ δ / 2)]
                  · have hge : δ ≤ |((v.atSide s)[i]).1| := by
                      have hmemM : (v.atSide s)[i] ∈ M := List.mem_filter.2 ⟨List.getElem_mem _, h0'⟩
                      have hneM : M ≠ [] := List.ne_nil_of_mem hmemM
                      dsimp [δ]; rw [dif_neg hneM]
                      have hmem_map : |((v.atSide s)[i]).1| ∈ M.map (fun m => |m.1|) :=
                        List.mem_map.2 ⟨_, hmemM, rfl⟩
                      clear hneM hmemM
                      induction (M.map (fun m => |m.1|)) with
                      | nil => cases hmem_map
                      | cons a l ih =>
                        simp only [List.foldr_cons]
                        rcases List.mem_cons.1 hmem_map with rfl | hl
                        · exact min_le_left _ _
                        · exact (min_le_right _ _).trans (ih hl)
                    have hlt1 : ¬ |((v.atSide s)[i]).1| ≤ δ / 2 := by linarith
                    have hlt2 : ¬ |((v.atSide s)[i]).1| ≤ 0 := by linarith
                    simp [hlt1, hlt2]
              obtain ⟨x, hx, hxc⟩ := hex_small
              rw [← hxc, hv_reads.2.2 x hx]
              have hpx_ray : p.atReal x ∈ s.ray := by
                have hmem := hp_of.2.2.2.2.2.2.2.2.1 x hx
                rw [hp_side] at hmem
                obtain ⟨y, hy, hye⟩ := hmem
                have : p.atReal x = y := by
                  unfold Pocket.atReal; rw [hye]; simp [realPt]
                rwa [this]
              linarith [hw_nn _ hpx_ray]
            · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
              have hx_ray : s.sign * r ∈ s.ray := by
                cases s <;> show 0 < _ * _ <;> simp [Side.sign] <;> linarith
              have habs : |s.sign * r| = r := by
                rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul,
                  abs_of_pos hrpos]
              rw [← habs, hv_reads.2.2 (s.sign * r) hx_ray]
              have hpx_ray : p.atReal (s.sign * r) ∈ s.ray := by
                have hmem := hp_of.2.2.2.2.2.2.2.2.1 (s.sign * r) hx_ray
                rw [hp_side] at hmem
                obtain ⟨y, hy, hye⟩ := hmem
                have : p.atReal (s.sign * r) = y := by
                  unfold Pocket.atReal; rw [hye]; simp [realPt]
                rwa [this]
              linarith [hw_nn _ hpx_ray]
        have hbr_noInt := ae_noRealInterval_chordal hk hv_legal s.opp
        rw [← hv_law.2] at hbr_noInt
        have hbr_y := ae_of_ae_map hv_law.1 hbr_noInt
        filter_upwards [hPasted, hbr_y] with y hyP ⟨hbr_s, hbr_ch, hbr_no⟩ ⟨hy_s, hy_ch, hy_int⟩
        exact exists_good_rat_cut_of_pasted hc_simp hc_ch hc_int hy_s hy_ch hy_int
          hp_of hp_side hp0 hp1 (hyP.2.2.2.1 p hp_of hp_side) hbr_s hbr_ch hbr_no
      -- Disintegrate back to `P_ref` using `hGiv` on the Borel set `{(c, y) | ∃ q, GoodRatCut c y q.1 q.2}`!
      have hmeas_cut : MeasurableSet {p : Curve × Curve | ∃ q : ℚ × ℚ, GoodRatCut p.1 p.2 q.1 q.2} := by
        letI : MetricSpace Sph := CurveBorel.sphMetric
        haveI : BorelSpace Sph := PathMeasurable.sph_borel
        have hEq : {p : Curve × Curve | ∃ q : ℚ × ℚ, GoodRatCut p.1 p.2 q.1 q.2} =
            ⋃ q : ℚ × ℚ, {p : Curve × Curve | GoodRatCut p.1 p.2 q.1 q.2} := by
          ext p; simp
        rw [hEq]
        refine MeasurableSet.iUnion fun q => ?_
        -- Express both compact-disjointness conditions as countable rational distance bounds using `N1_1.measurable_run`!
        let Q₁ := {s : ℚ // (q.1 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1}
        let Q₂ := {t : ℚ // 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ (q.2 : ℝ)}
        let Q₀ := {s : ℚ // 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1}
        have hdisj_iff : ∀ p : Curve × Curve,
            ((q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1) →
            (Disjoint (p.1.run '' Icc (q.1 : ℝ) 1) (p.2.run '' Icc 0 (q.2 : ℝ)) ↔
              ∃ n : ℕ, ∀ (s : Q₁) (t : Q₂), (1 : ℝ) / (n + 1) ≤ dist (p.1.run s.1) (p.2.run t.1)) := by
          intro p hq
          have hc1 := N17_2Window.continuous_run p.1
          have hc2 := N17_2Window.continuous_run p.2
          constructor
          · intro hdisj
            have hK : IsCompact (Icc (q.1 : ℝ) 1 ×ˢ Icc (0 : ℝ) q.2) := isCompact_Icc.prod isCompact_Icc
            have hne : (Icc (q.1 : ℝ) 1 ×ˢ Icc (0 : ℝ) q.2).Nonempty :=
              ⟨(q.1, 0), ⟨le_rfl, hq.1.2.le⟩, ⟨le_rfl, hq.2.1.le⟩⟩
            have hf : Continuous (fun x : ℝ × ℝ => dist (p.1.run x.1) (p.2.run x.2)) :=
              continuous_dist.comp ((hc1.comp continuous_fst).prodMk (hc2.comp continuous_snd))
            obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
            have hpos : 0 < dist (p.1.run x₀.1) (p.2.run x₀.2) := dist_pos.2 fun heq =>
              Set.disjoint_left.1 hdisj ⟨x₀.1, hx₀.1, rfl⟩ ⟨x₀.2, hx₀.2, heq.symm⟩
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
            exact ⟨n, fun s t => hn.le.trans (hmin ⟨s.2, t.2⟩)⟩
          · rintro ⟨n, hn⟩
            rw [Set.disjoint_left]
            rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
            -- By continuity of `dist (p.1.run ·) (p.2.run ·)` and density of `Q₁ × Q₂`, `dist ≥ 1/(n+1) > 0`!
            have hf : Continuous (fun x : ℝ × ℝ => dist (p.1.run x.1) (p.2.run x.2)) :=
              continuous_dist.comp ((hc1.comp continuous_fst).prodMk (hc2.comp continuous_snd))
            have hop : IsOpen {x : ℝ × ℝ | dist (p.1.run x.1) (p.2.run x.2) < 1 / ((n : ℝ) + 1)} :=
              isOpen_lt hf continuous_const
            have hmem : (s, t) ∈ {x : ℝ × ℝ | dist (p.1.run x.1) (p.2.run x.2) < 1 / ((n : ℝ) + 1)} := by
              change dist (p.1.run s) (p.2.run t) < _
              rw [heq, dist_self]; positivity
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hop (s, t) hmem
            have hlo1 : max (q.1 : ℝ) (s - δ) < min 1 (s + δ) := by
              simp only [lt_min_iff, max_lt_iff]
              exact ⟨⟨hq.1.2, by linarith [hs.1]⟩, ⟨by linarith [hs.2], by linarith⟩⟩
            have hlo2 : max (0 : ℝ) (t - δ) < min (q.2 : ℝ) (t + δ) := by
              simp only [lt_min_iff, max_lt_iff]
              exact ⟨⟨hq.2.1, by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith⟩⟩
            obtain ⟨qs, hqs1, hqs2⟩ := exists_rat_btwn hlo1
            obtain ⟨qt, hqt1, hqt2⟩ := exists_rat_btwn hlo2
            have hqs_mem : (q.1 : ℝ) ≤ qs ∧ (qs : ℝ) ≤ 1 :=
              ⟨(le_max_left _ _).trans hqs1.le, hqs2.le.trans (min_le_left _ _)⟩
            have hqt_mem : 0 ≤ (qt : ℝ) ∧ (qt : ℝ) ≤ q.2 :=
              ⟨(le_max_left _ _).trans hqt1.le, hqt2.le.trans (min_le_left _ _)⟩
            have hdist_st : dist ((qs : ℝ), (qt : ℝ)) (s, t) < δ := by
              rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
              exact ⟨⟨by linarith [(le_max_right _ _).trans_lt hqs1],
                      by linarith [hqs2.trans_le (min_le_right _ _)]⟩,
                     ⟨by linarith [(le_max_right _ _).trans_lt hqt1],
                      by linarith [hqt2.trans_le (min_le_right _ _)]⟩⟩
            exact not_lt.2 (hn ⟨qs, hqs_mem⟩ ⟨qt, hqt_mem⟩) (hball hdist_st)
        have hmiss_iff : ∀ p : Curve × Curve,
            (p.2.run q.2 ∉ p.1.trace ↔
              ∃ n : ℕ, ∀ s : Q₀, (1 : ℝ) / (n + 1) ≤ dist (p.2.run q.2) (p.1.run s.1)) := by
          intro p
          have hc1 := N17_2Window.continuous_run p.1
          constructor
          · intro hmiss
            have hf : Continuous (fun s : ℝ => dist (p.2.run q.2) (p.1.run s)) :=
              continuous_const.dist hc1
            obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, zero_le_one, le_rfl⟩ hf.continuousOn
            have hpos : 0 < dist (p.2.run q.2) (p.1.run s₀) :=
              dist_pos.2 fun heq => hmiss ⟨s₀, hs₀, heq.symm⟩
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
            exact ⟨n, fun s => hn.le.trans (hmin s.2)⟩
          · rintro ⟨n, hn⟩ ⟨s, hs, heq⟩
            have hf : Continuous (fun r : ℝ => dist (p.2.run q.2) (p.1.run r)) :=
              continuous_const.dist hc1
            have hop : IsOpen {r : ℝ | dist (p.2.run q.2) (p.1.run r) < 1 / ((n : ℝ) + 1)} :=
              isOpen_lt hf continuous_const
            have hmem : s ∈ {r : ℝ | dist (p.2.run q.2) (p.1.run r) < 1 / ((n : ℝ) + 1)} := by
              change dist (p.2.run q.2) (p.1.run s) < _
              rw [heq, dist_self]; positivity
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hop s hmem
            have hlo : max (0 : ℝ) (s - δ) < min 1 (s + δ) := by
              simp only [lt_min_iff, max_lt_iff]
              exact ⟨⟨zero_lt_one, by linarith [hs.1]⟩, ⟨by linarith [hs.2], by linarith⟩⟩
            obtain ⟨qs, hqs1, hqs2⟩ := exists_rat_btwn hlo
            have hqs_mem : 0 ≤ (qs : ℝ) ∧ (qs : ℝ) ≤ 1 :=
              ⟨(le_max_left _ _).trans hqs1.le, hqs2.le.trans (min_le_left _ _)⟩
            have hd : dist (qs : ℝ) s < δ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [(le_max_right _ _).trans_lt hqs1],
                     by linarith [hqs2.trans_le (min_le_right _ _)]⟩
            exact not_lt.2 (hn ⟨qs, hqs_mem⟩) (hball hd)
        by_cases hq : (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1
        · have hset_eq : {p : Curve × Curve | GoodRatCut p.1 p.2 q.1 q.2} =
              (⋃ n : ℕ, ⋂ s : Q₁, ⋂ t : Q₂,
                {p : Curve × Curve | (1 : ℝ) / (n + 1) ≤ dist (p.1.run s.1) (p.2.run t.1)}) ∩
              (⋃ n : ℕ, ⋂ s : Q₀,
                {p : Curve × Curve | (1 : ℝ) / (n + 1) ≤ dist (p.2.run q.2) (p.1.run s.1)}) := by
            ext p
            simp only [mem_setOf_eq, GoodRatCut, hq.1, hq.2, true_and, mem_inter_iff, mem_iUnion,
              mem_iInter]
            exact and_congr (hdisj_iff p hq) (hmiss_iff p)
          rw [hset_eq]
          refine (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun s => MeasurableSet.iInter fun t =>
            measurableSet_le measurable_const (continuous_dist.measurable.comp
              (((N1_1.measurable_run s.1).comp measurable_fst).prodMk
                ((N1_1.measurable_run t.1).comp measurable_snd)))).inter
            (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun s =>
              measurableSet_le measurable_const (continuous_dist.measurable.comp
                (((N1_1.measurable_run q.2).comp measurable_snd).prodMk
                  ((N1_1.measurable_run s.1).comp measurable_fst))))
        · have hempty : {p : Curve × Curve | GoodRatCut p.1 p.2 q.1 q.2} = ∅ := by
            ext p; simp [GoodRatCut, not_and_or.1 hq]
          rw [hempty]; exact MeasurableSet.empty
      -- Now compute `P_ref {g | ¬ ∃ q, GoodRatCut (A g) (B g) q.1 q.2} = 0` via `hGiv.2.2.2.2`!
      have hbad0 : P_ref {g | ¬ ∃ q : ℚ × ℚ, GoodRatCut (A g) (B g) q.1 q.2} = 0 := by
        -- Use `P_ref.map (A, B) = (P_ref.map A) ⊗ₘ (K · map Prod.fst)` on the measurable bad set!
        let Bad : Set (Curve × Curve) := {p | ¬ ∃ q : ℚ × ℚ, GoodRatCut p.1 p.2 q.1 q.2}
        have hBad_m : MeasurableSet Bad := hmeas_cut.compl
        let GoodB : Set Curve := {y | y.Simple ∧ halfChord y ∧ MapsTo y.run (Ioo 0 1) half}
        have hGoodB_compl : P_ref {g | B g ∉ GoodB} = 0 := ae_iff.1 hB_int
        have hsub : {g | ¬ ∃ q : ℚ × ℚ, GoodRatCut (A g) (B g) q.1 q.2} ⊆
            {g | B g ∉ GoodB} ∪ {g | (A g, B g) ∈ Bad ∩ (univ ×ˢ GoodB)} := by
          intro g hg
          by_cases hB' : B g ∈ GoodB
          · exact Or.inr ⟨hg, trivial, hB'⟩
          · exact Or.inl hB'
        -- Show `P_ref ((A, B) ⁻¹' Bad) = ∫⁻ c, (K c).map Prod.fst {y | (c, y) ∈ Bad} ∂(P_ref.map A) = 0`.
        have hK_bad0 : ∀ᵐ c ∂P_ref.map A,
            ((K c).map Prod.fst) {y | (c, y) ∈ Bad ∧ y ∈ GoodB} = 0 := by
          filter_upwards [hsec_ae] with c hc
          rw [← ae_iff]
          filter_upwards [hc] with y hy hbad
          exact hbad.1 (hy hbad.2)
        have hgood_sec : ∀ᵐ c ∂P_ref.map A, ((K c).map Prod.fst) GoodBᶜ = 0 := by
          -- `P_ref.map B = ∫ (K c).map Prod.fst ∂(P_ref.map A)` gives `((K c).map Prod.fst) GoodBᶜ = 0` a.e.
          let N_B := toMeasurable (P_ref.map B) GoodBᶜ
          have hNB_m : MeasurableSet N_B := measurableSet_toMeasurable _ _
          have hNB0 : P_ref (B ⁻¹' N_B) = 0 := by
            have h1 : P_ref.map B N_B = 0 := by
              rw [measure_toMeasurable]
              exact le_antisymm (by
                have hle := Measure.map_apply_le (measurable_fst.comp_aemeasurable hGiv.2.1) (s := GoodBᶜ)
                -- Direct via `AeFactor.ae_map_of_ae`!
                exact (ae_iff.1 (AeFactor.ae_map_of_ae (measurable_fst.comp_aemeasurable hGiv.2.1).measurable_mk
                  (by filter_upwards [hB_int, (measurable_fst.comp_aemeasurable hGiv.2.1).ae_eq_mk]
                      with g h1 h2; rwa [← h2]))).le) (zero_le _)
            rw [← Measure.map_apply_of_aemeasurable (measurable_fst.comp_aemeasurable hGiv.2.1) hNB_m]
            exact h1
          have hint0 : ∫⁻ g, K (A g) (Prod.fst ⁻¹' N_B) ∂P_ref = 0 := by
            have hgiv := hGiv.2.2.2.2 univ (Prod.fst ⁻¹' N_B) MeasurableSet.univ (measurable_fst hNB_m)
            simpa [Measure.restrict_univ] using hgiv.symm.trans hNB0
          have hint0_map : ∫⁻ c, K c (Prod.fst ⁻¹' N_B) ∂(P_ref.map A) = 0 := by
            rw [lintegral_map' ((Measure.measurable_coe (measurable_fst hNB_m)).comp_aemeasurable hGiv.2.2.1)
              hGiv.1]
            exact hint0
          have hae0 := (lintegral_eq_zero_iff' ((Measure.measurable_coe (measurable_fst hNB_m)).comp_aemeasurable hGiv.2.2.1)).1 hint0_map
          filter_upwards [hae0] with c hc
          have h1 : ((K c).map Prod.fst) N_B = 0 := by
            rw [Measure.map_apply measurable_fst hNB_m]; exact hc
          exact measure_mono_null (subset_toMeasurable _ _) h1
        -- Therefore `((K c).map Prod.fst) {y | (c, y) ∈ Bad} = 0` a.e., so integrating over `c` via `hGiv` gives `0`!
        have hK_all0 : ∀ᵐ c ∂P_ref.map A, K c {z | (c, z.1) ∈ Bad} = 0 := by
          filter_upwards [hK_bad0, hgood_sec] with c h1 h2
          rw [← Measure.map_apply measurable_fst (measurable_prodMk_left hBad_m)]
          refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 h2)
          by_cases hyG : y ∈ GoodB
          · exact Or.inl ⟨hy, hyG⟩
          · exact Or.inr hyG
        have hBad_joint_0 : (P_ref.map fun g => (A g, (B g, H' g))) {p | (p.1, p.2.1) ∈ Bad} = 0 := by
          -- Express via `Measure.compProd` of `P_ref.map A` and `K`.
          have hprod_eq : P_ref.map (fun g => (A g, (B g, H' g))) =
              (P_ref.map A).compProd (Kernel.mk (fun c => (hGiv.2.2.1.mk K) c) (hGiv.2.2.1.measurable_mk)) := by
            apply Measure.ext_prod
            intro S T hS hT
            rw [Measure.map_apply_of_aemeasurable (hGiv.1.prodMk hGiv.2.1) (hS.prod hT),
              Measure.compProd_apply_prod hS hT]
            have h1 := hGiv.2.2.2.2 S T hS hT
            rw [show (fun g => (A g, (B g, H' g))) ⁻¹' (S ×ˢ T) = {g | A g ∈ S ∧ (B g, H' g) ∈ T} from rfl, h1]
            rw [← setLIntegral_map' hS ((Measure.measurable_coe hT).comp_aemeasurable hGiv.2.2.1) hGiv.1]
            refine setLIntegral_congr_fun_ae hS ?_
            filter_upwards [hGiv.2.2.1.ae_eq_mk] with c hc _
            simp [hc]
          rw [hprod_eq, Measure.compProd_apply ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hBad_m)]
          refine lintegral_eq_zero_of_ae_eq_zero ?_
          filter_upwards [hK_all0, hGiv.2.2.1.ae_eq_mk] with c hc hmk
          simpa [← hmk] using hc
        rw [Measure.map_apply_of_aemeasurable (hGiv.1.prodMk hGiv.2.1)
          ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hBad_m)] at hBad_joint_0
        exact hBad_joint_0
      exact ae_iff.2 hbad0
    cases e with
    | right =>
      exact hgood_of_cond L R (fun g => shift g (-d)) (refWordR k d) .right hL_int hR_int
        (fun x _ => by simp [refWordR, Word.one, Word.cum]) h53.1
    | left =>
      exact hgood_of_cond R L id (refWordL k d) .left hR_int hL_int
        (fun x _ => by simp [refWordL, Word.one, Word.cum]) h53.2
  -- Combine `hcut_ae` with `hSL_stage`, `hSR_stage`, `hSL_path_ae`, `hSR_path_ae` via `exists_capSep_of_goodRatCut`!
  have hcap_ae : ∀ᵐ g ∂P_ref, ∃ t : ℚ × ℚ, CapSep (S₁ g) (S₂ g) t.1 t.2 := by
    filter_upwards [hcut_ae, hSL_stage, hSR_stage, hSL_path_ae, hSR_path_ae] with
        g ⟨q, hq⟩ hSLs hSRs hSLp hSRp
    cases e with
    | right =>
      simp only [Side.select] at hq ⊢
      rw [← hSLp, ← hSRp] at hq
      exact exists_capSep_of_goodRatCut hSLs.1 hSLs.2.1 hSLs.2.2.1 hSLs.2.2.2
        hSRs.1 hSRs.2.1 hSRs.2.2.1 hSRs.2.2.2 hq
    | left =>
      simp only [Side.select] at hq ⊢
      rw [← hSLp, ← hSRp] at hq
      exact exists_capSep_of_goodRatCut hSRs.1 hSRs.2.1 hSRs.2.2.1 hSRs.2.2.2
        hSLs.1 hSLs.2.1 hSLs.2.2.1 hSLs.2.2.2 hq
  exact exists_pos_prob_capSep S₁ S₂ hcap_ae

end IGBlueprint.Lib.N27_4
