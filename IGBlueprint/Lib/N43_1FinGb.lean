import IGBlueprint.Lib.N22_1Local
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N26_1FinPas

/-!
# Node 43.1: the stopped ray without its lift is a local function of the field

`bareLocal`: if the plane ray is a measurable function of the field modulo its period, then the ray
stopped on leaving `V`, without the integer of its lift, is a measurable function of the field modulo
the period on every window `O` around the closure of `V`. The proof is that of `N22_1Local.planeLocal`.
`exists_graph`: one function serves the plane and all proper domains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
open IGBlueprint.Lib.N22_1Local (ae_ray isProb_rayLaw stdAe_rayLaw recordStop_exitTime)
open IGBlueprint.Lib.N26_1Fin (bare)

variable {p : Seed} {U V O : Window}

/-- Equal phases and equal end values of two continuous lifts give equal lifts. -/
theorem lift_eq {u v : ℝ → ℝ} {T : ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ s, cis (u s) = cis (v s)) (hT : u T = v T) : u = v := by
  have hint : ∀ s, ∃ n : ℤ, (u s - v s) / (2 * π) = n := fun s => by
    have h1 := h s
    unfold cis at h1
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨n, ?_⟩
    have h2 : ((u s : ℝ) : ℂ) = (v s : ℂ) + n * (2 * π) := by
      have := mul_right_cancel₀ Complex.I_ne_zero (b := Complex.I)
        (a := ((u s : ℝ) : ℂ)) (c := (v s : ℂ) + n * (2 * π)) (by rw [hn]; ring)
      exact this
    have h3 : u s = v s + n * (2 * π) := by exact_mod_cast h2
    rw [h3]
    field_simp
    ring
  choose n hn using hint
  have hc : Continuous fun s => (n s : ℝ) := by
    simp only [← hn]
    exact (hu.sub hv).div_const _
  have hc' : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc
  have hconst : ∀ s, n s = n T := fun s =>
    (PreconnectedSpace.constant inferInstance hc').trans rfl
  funext s
  have h1 := hn s
  have h2 := hn T
  rw [hT, sub_self, zero_div] at h2
  rw [hconst s, ← h2, div_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · linarith
  · exact absurd h1 (by positivity)

/-- The record at the exit, read at rational times. -/
def bcode (V : Window) (e : PlaneRay) : ℝ × (ℚ → ℂ × ℝ × ℂ) :=
  (e.exitTime V, fun q => e.past (e.exitTime V) (q : ℝ))

theorem bare_eq_of_code {x y : PlaneRay} (hx : x ∈ Good) (hy : y ∈ Good)
    (h : bcode V x = bcode V y) : bare V x = bare V y := by
  have hTT : x.exitTime V = y.exitTime V := congrArg Prod.fst h
  set T := x.exitTime V with hTd
  have hq : ∀ q : ℚ, x.past T (q : ℝ) = y.past T (q : ℝ) := fun q => by
    have h1 : x.past T (q : ℝ) = y.past (y.exitTime V) (q : ℝ) := congrFun (congrArg Prod.snd h) q
    rwa [← hTT] at h1
  have hc : ∀ {e : PlaneRay}, e ∈ Good → Continuous (e.past T) := fun {e} he => by
    have h0 : Continuous fun s : ℝ => min s T := continuous_id.min continuous_const
    have h1 : Continuous cis := by unfold cis; fun_prop
    exact (h1.comp (he.1.comp h0)).prodMk ((he.2.2.comp h0).prodMk (he.2.1.comp h0))
  have hfun : x.past T = y.past T :=
    Rat.isDenseEmbedding_coe_real.dense.equalizer (hc hx) (hc hy) (funext hq)
  have hU : ∀ s, cis (x.U (min s T)) = cis (y.U (min s T)) := fun s =>
    congrArg Prod.fst (congrFun hfun s)
  have hX : ∀ s, x.X (min s T) = y.X (min s T) := fun s =>
    congrArg (fun z => z.2.1) (congrFun hfun s)
  have hη : ∀ s, x.η (min s T) = y.η (min s T) := fun s =>
    congrArg (fun z => z.2.2) (congrFun hfun s)
  have hf : fracTurn (x.U T) = fracTurn (y.U T) := by
    have := hU T
    rw [min_self] at this
    unfold fracTurn; rw [this]
  unfold bare
  rw [← hTT, ← hTd]
  unfold PlaneRay.noLift
  have e1 : (fun s => fracTurn (x.U T) + (x.U (min s T) - x.U T)) =
      fun s => fracTurn (y.U T) + (y.U (min s T) - y.U T) := by
    refine lift_eq (T := T) ?_ ?_ (fun s => ?_) (by simp [hf])
    · exact continuous_const.add ((hx.1.comp (continuous_id.min continuous_const)).sub
        continuous_const)
    · exact continuous_const.add ((hy.1.comp (continuous_id.min continuous_const)).sub
        continuous_const)
    · have key : ∀ {e : PlaneRay}, cis (fracTurn (e.U T) + (e.U (min s T) - e.U T)) =
          cis (e.U (min s T)) := fun {e} => by
        rw [N21_2.cis_add, show cis (fracTurn (e.U T)) = cis (e.U T) from
          N20_0.cis_fracTurn_view _, ← N21_2.cis_add, add_sub_cancel]
      rw [key, key, hU s]
  have e2 : x.X ∘ min T = y.X ∘ min T := funext fun s => by
    show x.X (min T s) = y.X (min T s)
    rw [min_comm]; exact hX s
  have e3 : x.η ∘ min T = y.η ∘ min T := funext fun s => by
    show x.η (min T s) = y.η (min T s)
    rw [min_comm]; exact hη s
  rw [e1, e2, e3]

theorem good_bare {e : PlaneRay} (h : e ∈ Good) : bare V e ∈ Good := good_noLift h _

theorem aemeasurable_bare {P : Measure PlaneRay} (h : ∀ᵐ e ∂P, e ∈ Good) (V : Window) :
    AEMeasurable (bare V) P := aemeasurable_noLift h (aemeasurable_exitTime h V)

/-- **The record at the exit determines the stopped ray without its lift.** -/
theorem exists_ofBcode (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O) :
    ∃ g : ℝ × (ℚ → ℂ × ℝ × ℂ) → RayPath, Measurable g ∧
      ∀ᵐ e ∂p.rayLaw, rayCode (bare V e) = g (bcode V e) := by
  have := isProb_rayLaw hp
  have hae := ae_ray hp h0 hVO
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Good := hae.mono fun _ h => h.1.1
  have hs1 : StandardBorelSpace (ℂ × ℝ × ℂ) := inferInstance
  have hs2 : StandardBorelSpace (ℚ → ℂ × ℝ × ℂ) := inferInstance
  have hs3 : StandardBorelSpace (ℝ × (ℚ → ℂ × ℝ × ℂ)) := inferInstance
  have hT : AEMeasurable (fun e : PlaneRay => e.exitTime V) p.rayLaw :=
    aemeasurable_exitTime hgood V
  have hcode : AEMeasurable (bcode V) p.rayLaw := by
    refine hT.prodMk ?_
    have h1 := N20_0.aemeasurable_plane_record (hae.mono fun e h => ⟨⟨h.1.1.1, h.1.1.2.1⟩,
      h.1.1.2.2⟩ : ∀ᵐ e ∂p.rayLaw, e ∈ N20_0.planeCont) hT p.ρ
    have h2 : Measurable fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
        fun q : ℚ => z.2.1 (q : ℝ) :=
      measurable_pi_iff.2 fun q => (measurable_pi_apply (q : ℝ)).comp
        (measurable_fst.comp measurable_snd)
    exact h2.comp_aemeasurable h1
  exact N26_1Fin.inj_factor (stdAe_rayLaw hp) hcode (G := fun e => rayCode (bare V e))
    (c := id) (d := id) (measurable_rayCode.comp_aemeasurable (aemeasurable_bare hgood V))
    measurable_id measurable_id (ae_of_all _ fun _ => rfl) hae
    fun x hx y hy h => by rw [bare_eq_of_code hx.1.1 hy.1.1 h]

/-- The events of the stopped ray without its lift belong to the past at the exit. -/
theorem measurableSet_bare (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O)
    {f : PlaneRay → RayPath} (hf : Measurable f)
    (hfe : ∀ᵐ e ∂p.rayLaw, f e = rayCode (bare V e))
    {B : Set RayPath} (hB : MeasurableSet B) :
    MeasurableSet[Fst (entrance p) fun e => e.exitTime V] {x : PlanePair p | f x.1 ∈ B} := by
  obtain ⟨g, hg, hge⟩ := exists_ofBcode hp h0 hVO
  have hrd : Measurable fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
      ((z.1, fun q : ℚ => z.2.1 (q : ℝ)) : ℝ × (ℚ → ℂ × ℝ × ℂ)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun q => (measurable_pi_apply (q : ℝ)).comp
      (measurable_fst.comp measurable_snd))
  refine mem_readSigma.2 ⟨(hf.comp measurable_fst) hB, _, (hg.comp hrd) hB, ?_⟩
  rw [← entrance_fst hp] at hge hfe
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hge,
    ae_of_ae_map measurable_fst.aemeasurable hfe] with x hx hx'
  show f x.1 ∈ B ↔ g (bcode V x.1) ∈ B
  rw [hx', hx]

/-- **Locality of the stopped ray without its lift.** -/
theorem bareLocal (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O)
    (hF : ∃ F, PlaneVersion p F) :
    ∃ k : ModField O p.r → RayPath, Measurable k ∧
      ∀ᵐ x ∂entrance p, k (x.2.part O) = rayCode (bare V x.1) := by
  classical
  obtain ⟨F, hF, hFe⟩ := hF
  have hJ := (isEntrance hp).2.1
  have := hJ.1
  have hr := r_pos hp
  have hsnd := entrance_snd hp
  have hW := (isWPField_wpField hr).1
  have hpart := measurable_part hr O
  have hray := ae_ray hp h0 hVO
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Good := hray.mono fun _ h => h.1.1
  rw [← entrance_fst hp] at hray
  have hray' := ae_of_ae_map measurable_fst.aemeasurable hray
  -- a measurable version of the code of the stopped ray
  have hbm : AEMeasurable (fun e => rayCode (bare V e)) p.rayLaw :=
    measurable_rayCode.comp_aemeasurable (aemeasurable_bare hgood V)
  set c : PlaneRay → RayPath := hbm.mk _ with hc
  have hcm : Measurable c := hbm.measurable_mk
  have hce : ∀ᵐ e ∂p.rayLaw, c e = rayCode (bare V e) := hbm.ae_eq_mk.mono fun _ h => h.symm
  have hce' : ∀ᵐ x ∂entrance p, c x.1 = rayCode (bare V x.1) := by
    rw [← entrance_fst hp] at hce
    exact ae_of_ae_map measurable_fst.aemeasurable hce
  have hT : ∀ᵐ x ∂entrance p, c x.1 = c (F x.2) := by
    filter_upwards [hFe] with x h1
    rw [h1]
  obtain ⟨M, n, hM⟩ := exists_stopData hJ (recordStop_exitTime hp h0 hVO)
  have key : ∀ B : Set RayPath, MeasurableSet B → ∃ C : Set (ModField O p.r), MeasurableSet C ∧
      ∀ᵐ h ∂wpField p.r, h ∈ (fun h => c (F h)) ⁻¹' B ↔ h.part O ∈ C := by
    intro B hB
    set S : Set (PlanePair p) := {x | c x.1 ∈ B}
    set S' : Set (WPField p.r) := (fun h => c (F h)) ⁻¹' B
    have hS' : MeasurableSet S' := (hcm.comp hF) hB
    let w : PlanePair p → ℂ := S.indicator fun _ => 1
    let b : WPField p.r → ℂ := S'.indicator fun _ => 1
    have hb : Measurable b := measurable_const.indicator hS'
    have hwb : ∀ᵐ x ∂entrance p, b x.2 = w x := by
      filter_upwards [hT] with x hx
      have h1 : x.2 ∈ S' ↔ x ∈ S := by
        show c (F x.2) ∈ B ↔ c x.1 ∈ B
        rw [hx]
      by_cases h : x ∈ S
      · rw [show w x = 1 from indicator_of_mem h _, show b x.2 = 1 from
          indicator_of_mem (h1.2 h) _]
      · rw [show w x = 0 from indicator_of_notMem h _, show b x.2 = 0 from
          indicator_of_notMem (fun h' => h (h1.1 h')) _]
    have hw : AEStronglyMeasurable[Fst (entrance p) fun e => e.exitTime V] w (entrance p) :=
      ((stronglyMeasurable_const (b := (1 : ℂ))).indicator
        (measurableSet_bare hp h0 hVO hcm hce hB)).aestronglyMeasurable
    have hwC : ∀ᵐ x ∂entrance p, ‖w x‖ ≤ 1 := Eventually.of_forall fun x => by
      by_cases h : x ∈ S
      · rw [show w x = 1 from indicator_of_mem h _, norm_one]
      · rw [show w x = 0 from indicator_of_notMem h _, norm_zero]; exact zero_le_one
    have hbC : ∀ h, ‖b h‖ ≤ 1 := fun h => by
      by_cases h' : h ∈ S'
      · rw [show b h = 1 from indicator_of_mem h' _, norm_one]
      · rw [show b h = 0 from indicator_of_notMem h' _, norm_zero]; exact zero_le_one
    have hint : ∀ φ : LQGMetric.TestOn ⊤, resonant p.r φ →
        ∫ h, h.character φ * b h ∂wpField p.r =
          ∫ x, x.2.character φ * w x ∂entrance p := fun φ hφ => by
      have hm := N21_2Fin.measurable_character (V := ⊤) hr hφ
      rw [← hsnd, integral_map measurable_snd.aemeasurable
        (f := fun h : WPField p.r => h.character φ * b h) (hm.mul hb).aestronglyMeasurable]
      exact integral_congr_ae (hwb.mono fun x hx => by simp only [hx])
    have hK : IsCompact (closure (points V)) := hVO.1
    have hloc := plane_local (r := p.r) hr hK
      ⟨0, interior_mono subset_closure (V.isOpen.interior_eq.symm ▸ h0)⟩ hVO.2 (b := b)
      (MemLp.of_bound hb.aestronglyMeasurable 1 (Eventually.of_forall hbC)) fun θ χ hχ => by
        have h1 := green_dir hp hJ hM hw hwC θ (by
          filter_upwards [hray'] with x hx _
          exact θ.2.2.2.trans (compl_subset_compl.2 (trace_sub hx.1.1 hx.2.1 h0 le_rfl))) 1 hχ
        simp only [one_smul, one_pow, one_mul] at h1
        rw [hint _ hχ, hint _ (resonant_add hχ (resonant_of_mass (mass_lapT θ)))]
        exact h1
    obtain ⟨b', hb', hbb'⟩ := hloc
    obtain ⟨C, hC, hCe⟩ := hb'.measurable (measurableSet_singleton (1 : ℂ))
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbb'] with h hh
    have h1 : h.part O ∈ C ↔ b' h = 1 := by
      have : h ∈ (fun x : WPField p.r => x.part O) ⁻¹' C ↔ h ∈ b' ⁻¹' {1} := by rw [hCe]
      exact this
    rw [h1, ← hh]
    constructor
    · exact fun h' => indicator_of_mem h' _
    · intro h'
      by_contra hn
      rw [show b h = 0 from indicator_of_notMem hn _] at h'
      exact zero_ne_one h'
  obtain ⟨k, hk, hke⟩ := N22_1Fin.known_factor (P := wpField p.r)
    (F := fun h : WPField p.r => h.part O) (M := fun h => c (F h)) key
  rw [← hsnd] at hke
  refine ⟨k, hk, ?_⟩
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hke, hT, hce'] with x h1 h2 h3
  rw [← h1, ← h2, h3]

end IGBlueprint.Lib.N43_1Fin
