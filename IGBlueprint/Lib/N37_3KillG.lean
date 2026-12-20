import IGBlueprint.Lib.N37_3KillM
import IGBlueprint.Lib.N1_1Runs
import IGBlueprint.Lib.N61_1U

/-!
# Node 37.3: the trace clause under the field law

The trace clause of the killed graph holds almost surely under the Gaussian law of mean `u₀`
(`ae_trace_kill`). The properties of the full stage used by `trace_kill` are read off a measurable
set of stages (`GoodK`):
* continuous driver, marks and trace, driver from `0`, infinite life;
* a generating transient trace exists for the driver (Leo's measurable `traceSet`), and the trace
  is the trace read off the driver (`StageLaw.ctrace`) at the rational times;
* the marks past the first are `0`, and the two root marks are the force images of `0` read at the
  rational times (as in `N1_1.MarkSet`).

Every stage of `GoodK` has those properties (`props_of_mem`), and the stage of IG I's coupling
lies in `GoodK` almost surely (`mem_of_props`). Since `GoodK` is measurable, the set of fields
whose graph lies in it is measurable, of full measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Kl

open IGBlueprint IGBlueprint.RootData InteractingSLE InteractingSLE.Sec7.Lemma71C
  InteractingSLE.Sec7.PocketTraversal InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.StageLaw (reg continuous_reg reg_eq measurable_reg)
open IGBlueprint.Lib.N1_1 (wR)

theorem ext_rat {α : Type*} [TopologicalSpace α] [T2Space α] {f g : ℝ≥0 → α}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ q : ℚ, f (q : ℝ).toNNReal = g (q : ℝ).toNNReal) :
    f = g := by
  have := Continuous.ext_on Rat.denseRange_cast (hf.comp continuous_real_toNNReal)
    (hg.comp continuous_real_toNNReal) (by rintro _ ⟨q, rfl⟩; exact h q)
  funext t
  simpa only [Function.comp_apply, Real.toNNReal_coe] using congrFun this t

theorem continuous_rightImg_nnK {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    Continuous fun t : ℝ≥0 => rightImg w x (t : ℝ) :=
  (continuousOn_rightImg hw x).comp_continuous NNReal.continuous_coe fun s => NNReal.coe_nonneg s

theorem adjacent_length (l r : ℝ) (s : Side) : ((Word.adjacent l r).atSide s).length = 1 := by
  cases s <;> rfl

theorem adjacent_xL {l r : ℝ} (i : Fin (Word.adjacent l r).left.length) :
    (Word.adjacent l r).xL i = 0 ∧ (i : ℕ) = 0 := by
  rcases i with ⟨k, hk⟩
  have : k = 0 := by simp [Word.adjacent] at hk; omega
  subst this
  exact ⟨rfl, rfl⟩

theorem adjacent_xR {l r : ℝ} (i : Fin (Word.adjacent l r).right.length) :
    (Word.adjacent l r).xR i = 0 ∧ (i : ℕ) = 0 := by
  rcases i with ⟨k, hk⟩
  have : k = 0 := by simp [Word.adjacent] at hk; omega
  subst this
  exact ⟨rfl, rfl⟩

/-! ### The good set -/

open Classical in
/-- Stages with the properties of IG I's stage for an adjacent word, read measurably. -/
def GoodK : Set Stage :=
  {a | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true} ∩ {a | a.W 0 = 0} ∩
    {a | decide (Continuous a.η) = true} ∩ {a | a.life = ⊤} ∩
    {a | (a.W, (⊤ : ℝ≥0∞)) ∈ Sec7.RandRestart.traceSet} ∩
    (⋂ q : ℚ, {a | a.η (q : ℝ).toNNReal = StageLaw.ctrace a.toDrive (q : ℝ).toNNReal}) ∩
    (⋂ i : ℕ, ⋂ q : ℚ, {a | a.V .left (i + 1) (q : ℝ).toNNReal = 0}) ∩
    (⋂ i : ℕ, ⋂ q : ℚ, {a | a.V .right (i + 1) (q : ℝ).toNNReal = 0}) ∩
    (⋂ q : ℚ, {a | a.V .right 0 (q : ℝ).toNNReal =
      rightImg (wR (reg a.W)) 0 (((q : ℝ).toNNReal : ℝ≥0) : ℝ)}) ∩
    (⋂ q : ℚ, {a | a.V .left 0 (q : ℝ).toNNReal =
      -rightImg (wR fun u => -reg a.W u) 0 (((q : ℝ).toNNReal : ℝ≥0) : ℝ)})

open Classical in
theorem measurableSet_goodK : MeasurableSet GoodK := by
  obtain ⟨mW, mV, ml, mη, mb, mηb⟩ := N1_1.stage_meas
  have mD : Measurable fun a : Stage => a.toDrive :=
    measurable_fst.comp (comap_measurable _ :
      Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)))
  have mVt : ∀ (s : Side) (i : ℕ) (t : ℝ≥0), Measurable fun a : Stage => a.V s i t :=
    fun s i t => (measurable_pi_apply t).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply s).comp mV))
  have hm : ∀ u, Measurable fun a : Stage => reg a.W u := fun u =>
    (measurable_pi_apply u).comp (measurable_reg (X := fun u (a : Stage) => a.W u)
      fun s => (measurable_pi_apply s).comp mW)
  have mL : ∀ t : ℝ≥0, Measurable fun a : Stage => rightImg (wR fun u => -reg a.W u) 0 t :=
    fun t => MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 _ le_rfl)
      (W := fun u (a : Stage) => -reg a.W u) (fun u => (hm u).neg)
      (fun a => (continuous_reg _).neg) 0 t
  refine (((((((((mb (measurableSet_singleton true)).inter
    (((measurable_pi_apply 0).comp mW) (measurableSet_singleton 0))).inter
    (mηb (measurableSet_singleton true))).inter (ml (measurableSet_singleton ⊤))).inter
    ((mW.prodMk measurable_const) Sec7.RandRestart.measurableSet_traceSet)).inter
    (MeasurableSet.iInter fun q => measurableSet_eq_fun ((measurable_pi_apply _).comp mη)
      ((measurable_pi_apply _).comp (N61_1.measurable_ctrace.comp mD)))).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun q =>
      measurableSet_eq_fun (mVt .left (i + 1) _) measurable_const)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun q =>
      measurableSet_eq_fun (mVt .right (i + 1) _) measurable_const)).inter
    (MeasurableSet.iInter fun q => measurableSet_eq_fun (mVt .right 0 _)
      (N1_1.measurable_rightImg_reg 0 _))).inter
    (MeasurableSet.iInter fun q => measurableSet_eq_fun (mVt .left 0 _) (mL _).neg)

/-! ### Stages of the good set -/

open Classical in
theorem props_of_mem {l r : ℝ} {a : Stage} (ha : a ∈ GoodK) :
    a.generated ∧ a.toDrive.frozen (Word.adjacent l r) ∧
      a.toDrive.transports (Word.adjacent l r) ∧ a.W 0 = 0 ∧ a.life = ⊤ := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h7'⟩, h8⟩, h9⟩ := ha
  obtain ⟨hW, hV⟩ := of_decide_eq_true h1
  have hη : Continuous a.η := of_decide_eq_true h3
  have hW0 : a.W 0 = 0 := h2
  have hl : a.life = ⊤ := h4
  simp only [mem_iInter, mem_setOf_eq] at h6 h7 h7' h8 h9
  -- generated
  have hgen : a.generated := by
    have hte : Sec7.RandRestart.TraceEvent a.W ⊤ :=
      (Sec7.RandRestart.mem_traceSet_iff hW.continuousOn hW0
        (fun _ h => absurd h (lt_irrefl _))).1 h5
    obtain ⟨η₀, hη₀, hη₀t⟩ := hte
    have hg := StageLaw.generated_ctrace (a := a.toDrive) (η₀ := η₀) (by rw [hl]; exact hη₀) hW
      hW0 (fun _ => hη₀t rfl)
    have he : StageLaw.ctrace a.toDrive = a.η :=
      ext_rat (StageLaw.continuous_creg _) hη fun q => (h6 q).symm
    rw [he] at hg
    exact hg
  -- frozen
  have hpad : ∀ s (i : ℕ), a.V s (i + 1) = fun _ => 0 := by
    intro s i
    cases s
    · exact ext_rat (hV _ (i + 1)) continuous_const fun q => h7 i q
    · exact ext_rat (hV _ (i + 1)) continuous_const fun q => h7' i q
  have hfr : a.toDrive.frozen (Word.adjacent l r) := by
    refine ⟨hW, hV, fun s i hi => ?_, fun t ht => ?_⟩
    · rw [adjacent_length] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact hpad s j
    · rw [hl] at ht
      exact absurd ht (by simp)
  -- the root marks
  have hR : ∀ t : ℝ≥0, a.V .right 0 t = rightImg (wR a.W) 0 t := by
    have e := ext_rat (hV .right 0) (continuous_rightImg_nnK (hW.comp continuous_real_toNNReal) 0)
      fun q => by rw [h8 q, reg_eq hW]; rfl
    exact fun t => congrFun e t
  have hL : ∀ t : ℝ≥0, a.V .left 0 t = -rightImg (wR fun u => -a.W u) 0 t := by
    have e := ext_rat (hV .left 0)
      (continuous_rightImg_nnK (hW.neg.comp continuous_real_toNNReal) 0).neg
      fun q => by rw [h9 q, reg_eq hW]; rfl
    exact fun t => congrFun e t
  have htr : a.toDrive.transports (Word.adjacent l r) := by
    intro t _
    have hsc : Continuous (a.toDrive.stopW t) := hW.comp (continuous_const.min continuous_id)
    have hs0 : a.toDrive.stopW t 0 = 0 := by
      show a.W (min t 0) = 0
      rw [min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le)]
      exact hW0
    have hagree : ∀ u : ℝ≥0, u ≤ t → ∀ ρ ∈ Icc (0 : ℝ) u,
        a.W ρ.toNNReal = a.toDrive.stopW t ρ.toNNReal := fun u hu ρ hρ => by
      show a.W ρ.toNNReal = a.W (min t ρ.toNNReal)
      rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hρ.2).trans hu)]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨hx, hi⟩ := adjacent_xL i
      refine ⟨_, (Certify2426.isLeftForceImage_iff).2 ⟨hsc, hs0, hx.le, fun s => rfl⟩,
        fun u hu => ?_⟩
      show a.V .left (i : ℕ) u = _
      rw [hi, hL, hx, neg_zero]
      congr 1
      refine Supp8.GB6.rightImg_congr (hsc.comp continuous_real_toNNReal).neg u.coe_nonneg
        fun ρ hρ => ?_
      show -a.W ρ.toNNReal = -a.toDrive.stopW t ρ.toNNReal
      rw [hagree u hu.2 ρ hρ]
    · obtain ⟨hx, hi⟩ := adjacent_xR i
      refine ⟨_, (Certify2426.isRightForceImage_iff).2 ⟨hsc, hs0, hx.ge, fun s => rfl⟩,
        fun u hu => ?_⟩
      show a.V .right (i : ℕ) u = _
      rw [hi, hR, hx]
      refine Supp8.GB6.rightImg_congr (hsc.comp continuous_real_toNNReal) u.coe_nonneg
        fun ρ hρ => hagree u hu.2 ρ hρ
  exact ⟨hgen, hfr, htr, hW0, hl⟩

theorem tendsto_norm_of_poleK {η : ℝ≥0 → ℂ} (h : Tendsto (pt ∘ η) atTop (𝓝 pole)) :
    Tendsto (fun t => ‖η t‖) atTop atTop := by
  have hcc : Tendsto η atTop (Filter.cocompact ℂ) := by
    rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  exact tendsto_norm_cocompact_atTop.comp hcc

open Classical in
theorem mem_of_props {l r : ℝ} {a : Stage} (hg : a.generated)
    (hfr : a.toDrive.frozen (Word.adjacent l r)) (htr : a.toDrive.transports (Word.adjacent l r))
    (hW0 : a.W 0 = 0) (hl : a.life = ⊤) : a ∈ GoodK := by
  have hW := hfr.1
  have hV := hfr.2.1
  have hη : Continuous a.η :=
    continuousOn_univ.1 (hg.1.2.1.mono fun t _ => by rw [mem_setOf_eq, hl]; exact le_top)
  have hgt : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by rw [← hl]; exact hg.1
  have hct : StageLaw.ctrace a.toDrive = a.η := by
    have hdt : (InteractingSLE.LP.drivingTrace (a.life, a.W)).2 =
        fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal :=
      congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq hg.1 hW.continuousOn hW0
        fun _ _ => rfl)
    unfold StageLaw.ctrace
    rw [hdt, StageLaw.creg_eq (InteractingSLE.Exist.continuous_trace_min hg.1.2.1)]
    funext t
    exact N37_3Stage.eta_min hg t
  have hlt : ∀ s : ℝ≥0, ((s + 1 : ℝ≥0) : ℝ≥0∞) < a.life := fun s => by
    rw [hl]; exact ENNReal.coe_lt_top
  have hsc : ∀ t : ℝ≥0, Continuous (a.toDrive.stopW t) := fun t =>
    hW.comp (continuous_const.min continuous_id)
  have hagree : ∀ s : ℝ≥0, ∀ ρ ∈ Icc (0 : ℝ) s,
      a.toDrive.stopW (s + 1) ρ.toNNReal = a.W ρ.toNNReal := fun s ρ hρ => by
    show a.W (min (s + 1) ρ.toNNReal) = a.W ρ.toNNReal
    rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hρ.2).trans (le_add_of_nonneg_right
      zero_le_one))]
  have hIcc : ∀ s : ℝ≥0, s ∈ Icc (0 : ℝ≥0) (s + 1) := fun s =>
    ⟨bot_le, le_add_of_nonneg_right zero_le_one⟩
  have hR : ∀ s : ℝ≥0, a.V .right 0 s = rightImg (wR a.W) 0 s := by
    intro s
    obtain ⟨-, hR⟩ := htr (s + 1) (hlt s)
    have i0 : Fin (Word.adjacent l r).right.length := ⟨0, by simp [Word.adjacent]⟩
    obtain ⟨v, hv, heq⟩ := hR i0
    obtain ⟨hx, hi⟩ := adjacent_xR i0
    have h1 := heq (hIcc s)
    have h2 := ((Certify2426.isRightForceImage_iff).1 hv).2.2.2 s
    rw [hx] at h2
    have h3 : a.V .right 0 s = a.toDrive.right (Word.adjacent l r) i0 s := by
      show a.V .right 0 s = a.V .right (i0 : ℕ) s
      rw [hi]
    rw [h3, h1, h2]
    exact Supp8.GB6.rightImg_congr (hW.comp continuous_real_toNNReal) s.coe_nonneg
      fun ρ hρ => hagree s ρ hρ
  have hL : ∀ s : ℝ≥0, a.V .left 0 s = -rightImg (wR fun u => -a.W u) 0 s := by
    intro s
    obtain ⟨hL, -⟩ := htr (s + 1) (hlt s)
    have i0 : Fin (Word.adjacent l r).left.length := ⟨0, by simp [Word.adjacent]⟩
    obtain ⟨v, hv, heq⟩ := hL i0
    obtain ⟨hx, hi⟩ := adjacent_xL i0
    have h1 := heq (hIcc s)
    have h2 := ((Certify2426.isLeftForceImage_iff).1 hv).2.2.2 s
    rw [hx, neg_zero] at h2
    have h3 : a.V .left 0 s = a.toDrive.left (Word.adjacent l r) i0 s := by
      show a.V .left 0 s = a.V .left (i0 : ℕ) s
      rw [hi]
    rw [h3, h1, h2]
    congr 1
    exact Supp8.GB6.rightImg_congr (hW.neg.comp continuous_real_toNNReal) s.coe_nonneg
      fun ρ hρ => by
        show -a.toDrive.stopW (s + 1) ρ.toNNReal = -a.W ρ.toNNReal
        rw [hagree s ρ hρ]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨decide_eq_true ⟨hW, hV⟩, hW0⟩, decide_eq_true hη⟩, hl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact (Sec7.RandRestart.mem_traceSet_iff hW.continuousOn hW0
      (fun _ h => absurd h (lt_irrefl _))).2 ⟨a.η, hgt, fun _ => tendsto_norm_of_poleK (hg.2.2.2 hl)⟩
  · exact mem_iInter.2 fun q => by rw [mem_setOf_eq, hct]
  · refine mem_iInter.2 fun i => mem_iInter.2 fun q => ?_
    rw [mem_setOf_eq, hfr.2.2.1 .left (i + 1) (by rw [adjacent_length]; omega)]
  · refine mem_iInter.2 fun i => mem_iInter.2 fun q => ?_
    rw [mem_setOf_eq, hfr.2.2.1 .right (i + 1) (by rw [adjacent_length]; omega)]
  · refine mem_iInter.2 fun q => ?_
    rw [mem_setOf_eq, reg_eq hW]
    exact hR _
  · refine mem_iInter.2 fun q => ?_
    rw [mem_setOf_eq, reg_eq hW]
    exact hL _

/-! ### The trace clause under the field law -/

/-- Under the Gaussian law of mean `u₀` the stage graph lies in the good set almost surely. -/
theorem ae_goodK {d : RootData} (hk : 0 < d.k) (hdl : -2 < d.l) (hdr : -2 < d.r)
    {G : HField → Stage} (hG : Measurable G) (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1) :
    ∀ᵐ g ∂gffLaw hWin (d.word.mean d.k), G g ∈ GoodK := by
  have hw : d.word.ordered := (N37_3.adjacent_ready hdl hdr).1
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, -⟩, hae⟩, -, hlaw⟩ := N37_3.coupled_spec hk hw
  haveI := hP
  have hhm : Measurable h := hC.2.1
  have hPh : e.law.map h = gffLaw hWin (d.word.mean d.k) := by
    have h1 := N37_3.coupled_snd hk hw
    rw [← hlaw, Measure.map_map measurable_snd (hXm.prodMk hhm)] at h1
    exact h1
  have hAX : ∀ᵐ ω ∂e.law, G (h ω) = X ω := by
    rw [← hlaw] at hGX
    exact ae_of_ae_map (hXm.prodMk hhm).aemeasurable hGX
  have hE : Evolves d.k d.word e.law F (Stage.toDrive ∘ X) B := ⟨hP, hC.1⟩
  have hR : Runs d.k d.word e.law X := ⟨hXm, ⟨F, B, hE⟩, hae⟩
  have hL : -2 < ∑ i, min (d.word.ρL i) 0 := by
    show -2 < ∑ i : Fin 1, min ([(0, d.l)].get i).2 0
    simpa using hdl
  have hRt : -2 < ∑ i, min (d.word.ρR i) 0 := by
    show -2 < ∑ i : Fin 1, min ([(0, d.r)].get i).2 0
    simpa using hdr
  have hlife := N15_2.life_eq_top_of_neg hL hRt hR
  have htr := N2_1.ae_reciprocal_transports hE
  have hpath := hC.1.2.2.2.2
  have hS : MeasurableSet {g | G g ∈ GoodK} := hG measurableSet_goodK
  rw [← hPh]
  refine (ae_map_iff hhm.aemeasurable hS).2 ?_
  filter_upwards [hAX, hae, hlife, htr, hpath] with ω hω hfg hl ht hp
  show G (h ω) ∈ GoodK
  rw [hω]
  exact mem_of_props hfg.2 hfg.1 ht.2 hp.1 hl

/-- The trace clause of the killed graph under the Gaussian law of mean `u₀`, from the parameters. -/
theorem ae_trace_kill' {d : RootData} (hk : 0 < d.k) (hdl : -2 < d.l) (hdr : -2 < d.r)
    (hI : IsOpen d.I) (h0 : (0 : ℝ) ∈ d.I) {G : HField → Stage}
    (hG : Measurable G) (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1) :
    ∀ᵐ g ∂gffLaw hWin (d.word.mean d.k), d.trace (killK d.I (G g)) := by
  filter_upwards [ae_goodK hk hdl hdr hG hGX] with g hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := props_of_mem (l := d.l) (r := d.r) hg
  exact trace_kill d hI h0 h1 h2 h3 h4 h5

/-- **The killed graph has the trace clause almost surely under the Gaussian law of mean `u₀`.** -/
theorem ae_trace_kill {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {G : HField → Stage}
    (hG : Measurable G) (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1) :
    ∀ᵐ g ∂gffLaw hWin (d.word.mean d.k), d.trace (killK d.I (G g)) :=
  ae_trace_kill' hd.1.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.1 hd.2.2.2.1 hG hGX

end IGBlueprint.Lib.N37_3Kl
