import IGBlueprint.Lib.N40_1FinTip

/-!
# Node 40.1: the input of the next strand

After a constant time and a turn, the localized weight, the new marks and the turned active field have
again the law described by `Inp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N30_2Rec

section Fresh

variable {Ω 𝓡 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝓡] {Q : Measure Ω} [IsFiniteMeasure Q]
  {k : ℝ} {R : Ω → 𝓡} {v : 𝓡 → Word} {g : Ω → HField}

omit [IsFiniteMeasure Q] in
theorem Fresh.congrR (h : Fresh Q k R v g) {R' : Ω → 𝓡} (hR : R =ᵐ[Q] R') : Fresh Q k R' v g := by
  refine ⟨h.mR.congr hR, h.mv, h.mg, ?_⟩
  rw [← Measure.map_congr hR, ← h.law]
  refine Measure.map_congr ?_
  filter_upwards [hR] with ω hω
  rw [hω]

theorem Fresh.congr_set {P : Measure Ω} [IsFiniteMeasure P] {A B : Set Ω}
    (h : Fresh (P.restrict A) k R v g) (hAB : A =ᵐ[P] B) : Fresh (P.restrict B) k R v g := by
  rwa [← Measure.restrict_congr_set hAB]

/-- The characteristic function of a turned word. -/
theorem char_turn (hk : flowing k) (w : Word) (θ : ℝ) (φ : HTest) :
    charGaussian (∫ z, (turnW k w θ).mean k z * φ z) (greenCov IGBlueprint.H φ φ) =
      cis (θ * chi k * mass φ) *
        charGaussian (∫ z, w.mean k z * φ z) (greenCov IGBlueprint.H φ φ) := by
  have := N7_1F.isProb_word k w
  have h1 := map_turn (κ := w.field k) (Y := id) hk.1 measurable_id Measure.map_id θ
  have hc : Measurable fun T : HField => cis (T φ) :=
    measurable_cis.comp (LQGMetric.measurable_distOn_apply φ)
  rw [← field_char, ← field_char, ← h1,
    integral_map (φ := fun y : HField => shift (id y) (θ * chi k))
      ((measurable_shift _).comp measurable_id).aemeasurable hc.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show cis (shift y (θ * chi k) φ) = cis (θ * chi k * mass φ) * cis (y φ)
  rw [N25_2Pin.shift_apply, ← cis_add, add_comm]

/-- The turned field. -/
theorem Fresh.turn (h : Fresh Q k R v g) (hk : flowing k) (θ : ℝ) :
    Fresh Q k R (fun r => turnW k (v r) θ) (fun ω => shift (g ω) (θ * chi k)) := by
  refine fresh_of_char h.mR (measurable_turnW h.mv k measurable_const)
    ((measurable_shift _).comp_aemeasurable h.mg) fun A hA φ => ?_
  simp only [char_turn hk]
  have h1 : ∀ ω, cis (shift (g ω) (θ * chi k) φ) = cis (θ * chi k * mass φ) * cis (g ω φ) := fun ω => by
    rw [N25_2Pin.shift_apply, ← cis_add, add_comm]
  simp only [h1]
  rw [integral_const_mul, integral_const_mul, h.char hA φ]

end Fresh

/-! ### The next input -/

variable {k δ : ℝ} {ρ : Side → List ℝ} {U : Set ℂ}

theorem ownT_const (q : ℝ≥0) : OwnT fun _ => (q : ℝ≥0∞) := ⟨measurable_const, fun _ _ _ _ => Iff.rfl⟩

/-- The marks after the time `q`. -/
def nx (k δ : ℝ) (ρ : Side → List ℝ) (q : ℝ≥0) (p : Mks × HField) : Mks :=
  ps (nextW (wd δ ρ p.1) (recT (fun _ => (q : ℝ≥0∞)) (str k δ ρ p)).1)

/-- The field after the time `q` and a turn. -/
def ng (k δ : ℝ) (ρ : Side → List ℝ) (q : ℝ≥0) (θ : ℝ) (p : Mks × HField) : HField :=
  shift (actT k (fun _ => (q : ℝ≥0∞)) (str k δ ρ p, p.2)) (θ * chi k)

theorem measurable_rec (q : ℝ≥0) : Measurable fun p : Mks × HField =>
    (recT (fun _ => (q : ℝ≥0∞)) (str k δ ρ p)).1 := by
  have h1 : Measurable (recT fun _ => (q : ℝ≥0∞)) := measurable_recT measurable_const
  have h2 := h1.comp (measurable_str k δ ρ)
  exact h2.fst

theorem measurable_nxw (q : ℝ≥0) : Measurable fun p : Mks × HField =>
    (wd δ ρ p.1, (recT (fun _ => (q : ℝ≥0∞)) (str k δ ρ p)).1) := by
  have h3 : Measurable fun p : Mks × HField => wd δ ρ p.1 := (measurable_wd δ ρ).comp measurable_fst
  exact h3.prodMk (measurable_rec q)

theorem measurable_nx (q : ℝ≥0) : Measurable (nx k δ ρ q) := by
  have h := measurable_ps.comp (measurable_nextW.comp (measurable_nxw (k := k) (δ := δ) (ρ := ρ) q))
  exact h

theorem measurable_wo (ρ : Side → List ℝ) : Measurable fun x : Mks => wo ρ x := by
  have h : ∀ s : Side, Measurable fun x : Mks => mk1 (ρ s) (x s) := fun s => by
    refine measurable_list_of fun j => ?_
    by_cases hj : j < (ρ s).length
    · have e : (fun x : Mks => (mk1 (ρ s) (x s))[j]?) = fun x => some (x s j, (ρ s).get ⟨j, hj⟩) := by
        funext x
        unfold mk1
        rw [List.getElem?_ofFn]
        simp [hj]
      rw [e]
      exact measurable_some₁ (((measurable_pi_apply j).comp (measurable_pi_apply s)).prodMk
        measurable_const)
    · have e : (fun x : Mks => (mk1 (ρ s) (x s))[j]?) = fun _ => none := by
        funext x
        unfold mk1
        rw [List.getElem?_ofFn]
        simp [hj]
      rw [e]
      exact measurable_const
  exact measurable_word (h .left) (h .right)

theorem measurable_ng (q : ℝ≥0) (θ : ℝ) : Measurable (ng k δ ρ q θ) :=
  (measurable_shift _).comp ((measurable_actT k measurable_const).comp
    ((measurable_str k δ ρ).prodMk measurable_snd))

section Values

variable {w : Word} {a : Stage}

theorem recT_reg (h : Reg w a) (hl : 0 < a.life) (T : Stage → ℝ≥0∞) :
    recT T a = core a (min (T a) a.life) := recT_eq T (regular_of h hl)

theorem fixS_reg (h : Reg w a) (hl : 0 < a.life) : fixS a = a := by
  unfold fixS
  rw [normS_eq (N2_3.good_of_regular (regular_of h hl)), ite_eq_left h.zero]

theorem nextW_reg (h : Reg w a) (hl : 0 < a.life) {q : ℝ≥0} (hq : (q : ℝ≥0∞) < a.life) :
    nextW w (recT (fun _ => (q : ℝ≥0∞)) a).1 = a.reword w q := by
  rw [recT_reg h hl]
  show nextW w (cutStage a (min (q : ℝ≥0∞) a.life)) = _
  rw [nextW_cut (cont_of_reg h hl) (min_le_right _ _) (by rw [min_eq_left hq.le]; exact ENNReal.coe_ne_top),
    min_eq_left hq.le, ENNReal.toNNReal_coe]

end Values

theorem nx_eq {p : Mks × HField} (h : Reg (wd δ ρ p.1) (str k δ ρ p)) (hl : 0 < (str k δ ρ p).life)
    {q : ℝ≥0} (hq : (q : ℝ≥0∞) < (str k δ ρ p).life) :
    nx k δ ρ q p = ps ((str k δ ρ p).reword (wd δ ρ p.1) q) :=
  congrArg ps (nextW_reg h hl hq)

theorem ng_eq {p : Mks × HField} (h : Reg (wd δ ρ p.1) (str k δ ρ p)) (hl : 0 < (str k δ ρ p).life)
    {q : ℝ≥0} (hq : (q : ℝ≥0∞) < (str k δ ρ p).life) (θ : ℝ) :
    ng k δ ρ q θ p = shift ((str k δ ρ p).active k p.2 q) (θ * chi k) := by
  unfold ng actT
  simp only
  rw [fixS_reg h hl, min_eq_left hq.le, ENNReal.toNNReal_coe]

/-- The history event read from the record. -/
theorem flag_iff {w : Word} {a : Stage} (h : Reg w a) (hl : 0 < a.life) (q : ℝ≥0) (E : Set Hst) :
    ((recT (fun _ => (q : ℝ≥0∞)) a).2 = false ∧ hist q (recT (fun _ => (q : ℝ≥0∞)) a).1 ∈ E) ↔
      a ∈ Alv q E := by
  rw [recT_reg h hl]
  unfold core
  simp only [decide_eq_false_iff_not, le_min_iff, le_refl, and_true, not_le]
  refine and_congr_right fun hq => ?_
  have e : hist q (cutStage a (min (q : ℝ≥0∞) a.life)) = hist q a := by
    rw [min_eq_left hq.le]
    unfold hist
    simp only [cutStage_W, cutStage_eta, cutT_coe]
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
    · simp only
      rw [min_eq_left (min_le_left q s)]
  rw [e]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Ω → ℝ} {x : Ω → Mks} {g : Ω → HField}

/-- **The next input.** -/
theorem Inp.next (h : Inp P k δ ρ κ x g) (hk : flowing k) (hδ : |δ| < 2) (hU : IsOpen U) (q : ℝ≥0)
    (θ : ℝ) : Inp P k (θ * chi k / lam k) (sh δ ρ)
      (fun ω => κ ω * loc k δ ρ U q (Avh U q) (x ω, g ω)) (fun ω => nx k δ ρ q (x ω, g ω))
      (fun ω => ng k δ ρ q θ (x ω, g ω)) := by
  have hxg : AEMeasurable (fun ω => (x ω, g ω)) P := h.mx.prodMk h.mg
  have hE := measurableSet_Avh hU q
  have hs : NullMeasurableSet {ω | 0 < κ ω} P := h.mκ.nullMeasurable measurableSet_Ioi
  have hreg := h.ae_reg hk hδ
  have hgen : ∀ ω, Continuous (str k δ ρ (x ω, g ω)).η → 0 < loc k δ ρ U q (Avh U q) (x ω, g ω) →
      (q : ℝ≥0∞) < (str k δ ρ (x ω, g ω)).life ∧ 0 < ((str k δ ρ (x ω, g ω)).η q).im := fun ω hc h1 => by
    have h2 := (mem_Alv_Avh hU hc).1 (loc_pos_iff.1 h1).2
    exact ⟨h2.1, h2.2.2⟩
  refine ⟨h.mκ.mul ((measurable_loc hE).comp_aemeasurable hxg), (measurable_nx q).comp_aemeasurable hxg,
    (measurable_ng q θ).comp_aemeasurable hxg, fun ω => mul_nonneg (h.k0 ω) (loc_mem _ _ _).1,
    fun ω => mul_le_one_of (h.k1 ω) (loc_mem _ _ _).1 (loc_mem _ _ _).2, ?_, ?_⟩
  · have hr : ∀ᵐ ω ∂P.restrict {ω | 0 < κ ω}, (wd δ ρ (x ω)).ready := by
      rw [ae_restrict_iff'₀ hs]
      filter_upwards [h.ord] with ω hω hpos
      exact ready_wd hδ (hω hpos).1 (hω hpos).2
    set T : ℝ × Mks → Stage → ℝ≥0∞ := fun _ _ => (q : ℝ≥0∞) with hT
    have h1 := h.fr.step (T := T) hk hr measurable_const fun _ => ownT_const q
    set v : ℝ × Mks → Word := fun p => wd δ ρ p.2 with hv
    set R1 : Ω → (ℝ × Mks) × (Stage × Bool) := fun ω => rcd k v T ((κ ω, x ω), g ω) with hR1
    have hu : {ω | (R1 ω).2.1.life < ⊤} = univ := by
      refine eq_univ_of_forall fun ω => ?_
      show (recT (T (κ ω, x ω)) _).1.life < ⊤
      rw [recT_life]
      exact (min_le_left _ _).trans_lt ENNReal.coe_lt_top
    rw [hu, Measure.restrict_univ] at h1
    set S : Set (Stage × Bool) := {b | b.2 = false ∧ hist q b.1 ∈ Avh U q} with hS
    let F : (ℝ × Mks) × (Stage × Bool) → ℝ := fun p => p.1.1 * (cU U ρ p.1.2 *
      (S.indicator (fun _ => 1) p.2))
    have hF : Measurable F := by
      refine (measurable_fst.comp measurable_fst).mul ((continuous_cU.measurable.comp
        (measurable_snd.comp measurable_fst)).mul ((measurable_const.indicator ?_).comp measurable_snd))
      exact (measurable_snd (measurableSet_singleton false)).inter
        (((measurable_hist q).comp measurable_fst) hE)
    let ψ : (ℝ × Mks) × (Stage × Bool) → ℝ × Mks := fun p => (F p, ps (nwd v p))
    have hψ : Measurable ψ := hF.prodMk (measurable_ps.comp (measurable_nwd h.fr.mv))
    have hA : MeasurableSet {p | 0 < F p} := hF measurableSet_Ioi
    have h2 := ((h1.restrict hA).comp hψ (v' := fun r => wo (sh δ ρ) r.2)
      ((measurable_wo _).comp measurable_snd) (ae_of_all _ fun ω => wo_reword _ _ _ _ _)).turn hk θ
    have hFeq : ∀ᵐ ω ∂P, 0 < κ ω → F (R1 ω) = κ ω * loc k δ ρ U q (Avh U q) (x ω, g ω) := by
      filter_upwards [hreg] with ω hω hpos
      have h3 := flag_iff (hω hpos).1 (hω hpos).2 q (Avh U q)
      show κ ω * (cU U ρ (x ω) * S.indicator (fun _ => 1) (recT (fun _ => (q : ℝ≥0∞)) (str k δ ρ (x ω, g ω)))) =
        κ ω * (cU U ρ (x ω) * _)
      congr 2
      unfold ia
      by_cases h4 : str k δ ρ (x ω, g ω) ∈ Alv q (Avh U q)
      · rw [indicator_of_mem h4, indicator_of_mem (s := S) (h3.2 h4)]
      · rw [indicator_of_notMem h4, indicator_of_notMem (s := S) fun h5 => h4 (h3.1 h5)]
    rw [Measure.restrict_restrict₀ ((h1.mR.nullMeasurable hA))] at h2
    have hset : (R1 ⁻¹' {p | 0 < F p} ∩ {ω | 0 < κ ω} : Set Ω) =ᵐ[P]
        {ω | 0 < κ ω * loc k δ ρ U q (Avh U q) (x ω, g ω)} := by
      filter_upwards [hFeq] with ω hω
      refine propext ⟨fun h3 => ?_, fun h3 => ?_⟩
      · show 0 < _
        rw [← hω h3.2]; exact h3.1
      · have h4 : 0 < κ ω := pos_of_mul_pos_left h3 (loc_mem _ _ _).1
        refine ⟨?_, h4⟩
        show 0 < F (R1 ω)
        rw [hω h4]; exact h3
    refine (h2.congr_set hset).congrR ?_
    have hs' : NullMeasurableSet {ω | 0 < κ ω * loc k δ ρ U q (Avh U q) (x ω, g ω)} P :=
      (h.mκ.mul ((measurable_loc hE).comp_aemeasurable hxg)).nullMeasurable measurableSet_Ioi
    refine (ae_restrict_iff'₀ hs').2 ?_
    filter_upwards [hFeq] with ω hω hpos
    have h4 : 0 < κ ω := pos_of_mul_pos_left hpos (loc_mem _ _ _).1
    exact Prod.ext (hω h4) rfl
  · filter_upwards [hreg, h.ord] with ω h1 h2 hpos
    have h3 : 0 < κ ω := pos_of_mul_pos_left hpos (loc_mem _ _ _).1
    have h4 := h1 h3
    have h5 := hgen ω h4.1.cont (pos_of_mul_pos_right hpos h3.le)
    rw [nx_eq h4.1 h4.2 h5.1]
    exact marks_tip h4.1 (h2 h3).1 h5.1 h5.2 _

end IGBlueprint.Lib.N40_1Fin
