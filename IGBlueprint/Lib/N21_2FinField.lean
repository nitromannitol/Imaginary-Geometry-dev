import IGBlueprint.Lib.N21_2FinRay
import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.KoebeAreaBound

/-! # Node 21.2: the plane field on a window, read from the disk field

For a window that is outside the hull at the time `s` for every generated ray, the plane field on
the window is a measurable function of the ray and the disk field (`aem_planeField`). The windows
`farWin n = {|z| > 4 e^{-n}}` are outside the hull at the time `-n`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0 N21_3

/-! ## Restriction and the canonical lift -/

section Canon

variable {V W : Window} {r : ℝ}

theorem canon_congr [Fact (points V).Nonempty] (hr : 0 < r) {g k : Fld V} (h : fieldCongr r g k) :
    canon r g = canon r k := by
  rw [← rep_reduce hr, ← rep_reduce hr, reduce_eq_iff.2 h]

theorem canon_rel (r : ℝ) (g : Fld V) : fieldCongr r g (canon r g) := ⟨_, rfl⟩

theorem restrict_test (hVW : V ≤ W) (φ : Test V) : ∃ ψ : Test W, (ψ : ℂ → ℝ) = φ :=
  exists_test_window φ (φ.tsupport_subset.trans hVW)

theorem restrict_shift [Fact (points V).Nonempty] [Fact (points W).Nonempty] (hVW : V ≤ W)
    (g : Fld W) (c : ℝ) : restrictField V (shift g c) = shift (restrictField V g) c := by
  refine fld_ext fun φ => ?_
  obtain ⟨ψ, hψ⟩ := restrict_test hVW φ
  rw [restrict_eval hVW _ φ ψ hψ, shift_apply, shift_apply, restrict_eval hVW _ φ ψ hψ]
  unfold mass
  rw [hψ]

theorem restrict_rel [Fact (points V).Nonempty] [Fact (points W).Nonempty] (hVW : V ≤ W)
    {g k : Fld W} (h : fieldCongr r g k) :
    fieldCongr r (restrictField V g) (restrictField V k) := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨j, restrict_shift hVW g _⟩

theorem restrict_restrict {U : Window} (hUV : U ≤ V) (hVW : V ≤ W) (g : Fld W) :
    restrictField U (restrictField V g) = restrictField U g := by
  refine fld_ext fun φ => ?_
  obtain ⟨ψ, hψ⟩ := restrict_test hUV φ
  obtain ⟨χ, hχ⟩ := restrict_test hVW ψ
  rw [restrict_eval hUV _ φ ψ hψ, restrict_eval hVW _ ψ χ hχ,
    restrict_eval (hUV.trans hVW) _ φ χ (hχ.trans hψ)]

theorem measurable_restrict (hVW : V ≤ W) : Measurable (restrictField V : Fld W → Fld V) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  obtain ⟨ψ, hψ⟩ := restrict_test hVW φ
  simp only [restrict_eval hVW _ φ ψ hψ]
  exact LQGMetric.measurable_distOn_iff.1 measurable_id ψ

theorem canon_restrict_canon [Fact (points V).Nonempty] [Fact (points W).Nonempty] (hr : 0 < r)
    (hVW : V ≤ W) (g : Fld W) :
    canon r (restrictField V (canon r g)) = canon r (restrictField V g) :=
  canon_congr hr ((fieldCongr_equivalence r).symm (restrict_rel hVW (canon_rel r g)))

end Canon

/-- The plane field restricts from window to window. -/
theorem planeField_restrict {V W : Window} (hVW : V ≤ W) {e : PlaneRay} (he : e.generated) (p : Seed)
    {s : ℝ} (hW : points W ⊆ e.exterior s) (k : DiskField) :
    restrictField V (planeField W e p s k) = planeField V e p s k := by
  have hV : points V ⊆ e.exterior s := (show points V ⊆ points W from hVW).trans hW
  refine fld_ext fun φ => ?_
  obtain ⟨φW, hφW⟩ := restrict_test hVW φ
  obtain ⟨ψ, hψ, -⟩ := exists_push (jd he hW) (ji he hW) (jm he hW) φW
  have hψ' : IsPush (e.jCoord s) V φ ψ := by
    have h := hψ.shrink (jd he hW) (ji he hW) (V' := V) hVW (by
      rw [hφW]
      exact fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h))
    rwa [hφW] at h
  rw [restrict_eval hVW _ φ φW hφW]
  unfold planeField
  rw [hψ.apply (jd he hW) (ji he hW) (jm he hW) (contOn_chartTerm he p hW) k,
    hψ'.apply (jd he hV) (ji he hV) (jm he hV) (contOn_chartTerm he p hV) k, hφW]

/-! ## Measurability -/

section Meas

variable {Ω : Type} [MeasurableSpace Ω] {R : Ω → PlaneRay}

theorem measurable_jCoord_version (hR : Measurable R) (hg : ∀ ω, (R ω).generated) {s : ℝ} {z : ℂ}
    (hz : ∀ ω, z ∈ (R ω).exterior s) : Measurable fun ω => (R ω).jCoord s z := by
  obtain ⟨F, G, hF, hG, hc, hE⟩ := exists_measurable_exteriorCorrection_from_trace default s
  have hη : Measurable fun ω => (R ω).η := measurable_planeη.comp hR
  have hf : ∀ ω, EqOn (F (R ω).η) (chart ((R ω).inv s)) (points punctured) := fun ω => (hE (R ω) (hg ω)).1
  have hcc := fun ω => chart_conf (hg ω) s
  have h1 : Measurable fun ω => Function.invFunOn (F (R ω).η) (points punctured) z :=
    N29_2.measurable_invFunOn_chart (V := punctured) (fun ω => (hcc ω).1.continuousOn.congr (hf ω))
      (fun ω => (hcc ω).2.1.congr (hf ω).symm) (fun w _ => (measurable_pi_apply w).comp (hF.comp hη)) z
  have h2 : (fun ω => (R ω).jCoord s z) = fun ω => Function.invFunOn (F (R ω).η) (points punctured) z := by
    funext ω
    have hw : (R ω).jCoord s z ∈ points punctured := by
      rw [points_punctured]; exact jCoord_mem (rd (hg ω) s) (hz ω)
    have hex : ∃ w ∈ points punctured, F (R ω).η w = z :=
      ⟨_, hw, by rw [hf ω hw]; exact chart_jCoord (rd (hg ω) s) (hz ω)⟩
    have h3 := Function.invFunOn_mem hex
    have h4 := Function.invFunOn_eq hex
    rw [hf ω h3] at h4
    refine (hcc ω).2.1 hw h3 ?_
    exact (chart_jCoord (rd (hg ω) s) (hz ω)).trans h4.symm
  rw [h2]; exact h1

theorem measurable_chartTerm_version (hR : Measurable R) (hg : ∀ ω, (R ω).generated) (p : Seed)
    {s : ℝ} {z : ℂ} (hz : ∀ ω, z ∈ (R ω).exterior s) :
    Measurable fun ω => (R ω).chartTerm p s z := by
  obtain ⟨F, G, hF, hG, hc, hE⟩ := exists_measurable_exteriorCorrection_from_trace p s
  have hη : Measurable fun ω => (R ω).η := measurable_planeη.comp hR
  have hj := measurable_jCoord_version hR hg hz
  have hw : ∀ ω, (R ω).jCoord s z ∈ points punctured := fun ω => by
    rw [points_punctured]; exact jCoord_mem (rd (hg ω) s) (hz ω)
  have hu : Measurable (Function.uncurry fun (w : points punctured) ω => G (R ω).η w) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => continuousOn_iff_continuous_domRestrict.1
        ((contOn_chart_back (hg ω) p s).congr (hE (R ω) (hg ω)).2))
      fun w => (measurable_pi_apply (w : ℂ)).comp (hG.comp hη)
  have h1 : Measurable fun ω => G (R ω).η ((R ω).jCoord s z) :=
    hu.comp ((hj.subtype_mk (h := hw)).prodMk measurable_id)
  have h2 : (fun ω => (R ω).chartTerm p s z) = fun ω => -G (R ω).η ((R ω).jCoord s z) := by
    funext ω
    rw [(hE (R ω) (hg ω)).2 (hw ω)]
    show _ = - -(R ω).chartTerm p s (chart ((R ω).inv s) ((R ω).jCoord s z))
    rw [chart_jCoord (rd (hg ω) s) (hz ω), neg_neg]
  rw [h2]; exact h1.neg

theorem measurable_planeField_version (hR : Measurable R) (hg : ∀ ω, (R ω).generated) (p : Seed)
    {s : ℝ} {W : Window} (hW : ∀ ω, points W ⊆ (R ω).exterior s) :
    Measurable fun x : DiskField × Ω => planeField W (R x.2) p s x.1 :=
  measurable_pullAdd_chartFamily (U := dWin) (V := W) (fun ω => (R ω).jCoord s)
    (fun ω => (R ω).chartTerm p s) (fun ω => jd (hg ω) (hW ω)) (fun ω => ji (hg ω) (hW ω))
    (fun ω => jm (hg ω) (hW ω))
    (fun _ hz => measurable_jCoord_version hR hg fun ω => hW ω hz)
    (fun ω => contOn_chartTerm (hg ω) p (hW ω))
    (fun _ hz => measurable_chartTerm_version hR hg p fun ω => hW ω hz)

end Meas

section Version

variable {p : Seed} [hg : Fact p.good]

/-- A version of the entrance ray which is fine everywhere. -/
theorem exists_fine_version : ∃ R : PlaneRay → PlaneRay, Measurable R ∧ (∀ e, FineRay (R e)) ∧
    ∀ᵐ e ∂p.rayLaw, R e = e := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_fine hg.out))
  have h1 : ∀ᵐ e ∂p.rayLaw, e ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  obtain ⟨e₀, he₀⟩ := h1.exists
  refine ⟨fun e => if e ∈ N then e₀ else e, Measurable.ite hNm measurable_const measurable_id,
    fun e => ?_, h1.mono fun e he => ite_eq_right he⟩
  show FineRay (if e ∈ N then e₀ else e)
  split_ifs with h
  · exact not_not.1 fun h' => he₀ (hN h')
  · exact not_not.1 fun h' => h (hN h')

variable (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]

theorem aem_planeField {s : ℝ} {W : Window}
    (hW : ∀ e : PlaneRay, e.generated → points W ⊆ e.exterior s) :
    AEMeasurable (fun x => planeField W x.1 p s x.2) (jt K p s) := by
  obtain ⟨R, hR, hRf, hRe⟩ := exists_fine_version (p := p)
  have h1 := measurable_planeField_version hR (fun e => (hRf e).1) p fun e => hW _ (hRf e).1
  have h2 : Measurable fun x : PlaneRay × DiskField => (x.2, x.1) :=
    measurable_snd.prodMk measurable_fst
  have h3 := Measurable.comp (g := fun x : DiskField × PlaneRay => planeField W (R x.2) p s x.1)
    (f := fun x : PlaneRay × DiskField => (x.2, x.1)) h1 h2
  have h4 : (fun x : PlaneRay × DiskField => planeField W x.1 p s x.2) =ᵐ[jt K p s]
      (fun x : DiskField × PlaneRay => planeField W (R x.2) p s x.1) ∘
        fun x : PlaneRay × DiskField => (x.2, x.1) :=
    (ae_jt K s hRe).mono fun x hx =>
      congrArg (fun e => planeField W e p s x.2) hx.symm
  exact AEMeasurable.congr h3.aemeasurable h4.symm

end Version

/-! ## The windows -/

/-- The window `{|z| > 4 e^{-n}}`. -/
def farWin (n : ℕ) : Window := ⟨{z | 4 * Real.exp (-(n : ℝ)) < ‖z‖}, isOpen_lt continuous_const continuous_norm⟩

theorem mem_farWin {n : ℕ} {z : ℂ} : z ∈ points (farWin n) ↔ 4 * Real.exp (-(n : ℝ)) < ‖z‖ := Iff.rfl

theorem farWin_mono {m n : ℕ} (h : m ≤ n) : farWin m ≤ farWin n := fun z hz => by
  have h1 : Real.exp (-(n : ℝ)) ≤ Real.exp (-(m : ℝ)) :=
    Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 h))
  exact lt_of_le_of_lt (by linarith) (show 4 * Real.exp (-(m : ℝ)) < ‖z‖ from hz)

instance (n : ℕ) : Fact (points (farWin n)).Nonempty :=
  ⟨⟨((4 * Real.exp (-(n : ℝ)) + 1 : ℝ) : ℂ), by
    rw [mem_farWin, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith⟩⟩

instance : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩

theorem norm_exterior {e : PlaneRay} (he : e.generated) {s : ℝ} {z : ℂ} (hz : 4 * Real.exp s < ‖z‖) :
    z ∈ e.exterior s := by
  by_contra h
  exact absurd ((KoebeAreaBound.generated_exterior_estimates he s).1 z h) (not_le.2 hz)

theorem farWin_subset (n : ℕ) (e : PlaneRay) (he : e.generated) :
    points (farWin n) ⊆ e.exterior (-(n : ℝ)) := fun _ hz => norm_exterior he hz

theorem farWin_subset' {n : ℕ} {s : ℝ} (hs : s ≤ -(n : ℝ)) (e : PlaneRay) (he : e.generated) :
    points (farWin n) ⊆ e.exterior s := fun _ hz => exterior_anti e hs (farWin_subset n e he hz)

theorem iUnion_farWin {z : ℂ} (hz : z ≠ 0) : ∃ n : ℕ, z ∈ points (farWin n) := by
  have h : Tendsto (fun n : ℕ => 4 * Real.exp (-(n : ℝ))) atTop (𝓝 (4 * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 4
  rw [mul_zero] at h
  exact ((tendsto_order.1 h).2 _ (norm_pos_iff.2 hz)).exists

end IGBlueprint.Lib.N21_2Fin
