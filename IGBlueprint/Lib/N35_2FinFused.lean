import IGBlueprint.Lib.N35_2FinFuse

/-!
# Node 35.2: fused words

`fus a f` writes one force path under all the labels of `a`, translated by the turns.
* `radial_fused`: the radial law of a word whose gaps all vanish is the image under `fus` of the
  law with one force of the total weight. The empty word is included.
* `ae_tip_fused`: hence its tip tends to the interior target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib N20_1Z
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)

variable {a b : CircleWord} {ε q μ : ℝ}

/-- The label paths of a fused word. -/
def fusV (a : CircleWord) (V : Angle) (i : ℕ) : Angle :=
  if h : i < a.data.length then fun t => V t - a.offset ⟨i, h⟩ else fun _ => 0

theorem fusV_idx (a : CircleWord) (V : Angle) (i : a.Idx) (t : ℝ≥0) :
    fusV a V i.val t = V t - a.offset i := by
  unfold fusV; rw [dite_eq_left i.2]

theorem fusV_zero (a : CircleWord) (V : Angle) {i : ℕ} (hi : a.data.length ≤ i) :
    fusV a V i = fun _ => 0 := by
  unfold fusV; rw [dite_eq_right (not_lt.2 hi)]

theorem fusV_sib (h : Sib a b) (V : Angle) : fusV b V = fusV a V := by
  funext i t
  by_cases hi : i < a.data.length
  · have h1 := fusV_idx a V ⟨i, hi⟩ t
    have h2 := fusV_idx b V (h.lab ⟨i, hi⟩) t
    rw [h.lab_offset] at h2
    exact h2.trans h1.symm
  · rw [fusV_zero a V (not_lt.1 hi), fusV_zero b V (by rw [h.length]; exact not_lt.1 hi)]

theorem continuous_fusV (a : CircleWord) {V : Angle} (hV : Continuous V) (i : ℕ) :
    Continuous (fusV a V i) := by
  unfold fusV
  split_ifs
  · exact hV.sub continuous_const
  · exact continuous_const

theorem fusV_comp (a : CircleWord) (V : Angle) (f : ℝ≥0 → ℝ≥0) (i : ℕ) :
    fusV a (V ∘ f) i = fusV a V i ∘ f := by
  unfold fusV
  split_ifs <;> rfl

/-- The path without the guard. -/
def fusR (a : CircleWord) (f : Radial) : Radial := ⟨f.W, fusV a (f.V 0), f.life⟩

/-- **One force path under all labels.** -/
def fus (a : CircleWord) (f : Radial) : Radial :=
  if f ∈ Cset then fusR a f else ⟨fun _ => 0, fun _ _ => 0, ⊤⟩

theorem fus_eq (a : CircleWord) {f : Radial} (hf : f ∈ Cset) : fus a f = fusR a f := ite_eq_left hf

theorem fus_sib (h : Sib a b) : fus b = fus a := by
  funext f; unfold fus fusR; rw [fusV_sib h]

theorem fus_mem (a : CircleWord) (f : Radial) : fus a f ∈ Cset := by
  unfold fus
  split_ifs with h
  · exact ⟨h.1, continuous_fusV a (h.2 0)⟩
  · exact ⟨continuous_const, fun _ => continuous_const⟩

theorem measurable_of_mem {α : Type*} [MeasurableSpace α] {F : α → Radial}
    (hW : ∀ t, Measurable fun x => (F x).W t) (hV : ∀ i t, Measurable fun x => (F x).V i t)
    (hl : Measurable fun x => (F x).life) (hc : ∀ x, F x ∈ Cset) : Measurable F := by
  refine measurable_comap_iff.2 ?_
  refine (Measurable.of_eval hW).prodMk ((Measurable.of_eval fun i => Measurable.of_eval (hV i)).prodMk
    (hl.prodMk ?_))
  have : ∀ x, decide (Continuous (F x).W ∧ ∀ i, Continuous ((F x).V i)) = true := fun x =>
    decide_eq_true (hc x)
  show Measurable fun x => decide (Continuous (F x).W ∧ ∀ i, Continuous ((F x).V i))
  simp only [this]
  exact measurable_const

theorem measurable_W (t : ℝ≥0) : Measurable fun r : Radial => r.W t :=
  (measurable_pi_apply t).comp (measurable_fst.comp RadTransfer.measurable_obs)

theorem measurable_V (i : ℕ) (t : ℝ≥0) : Measurable fun r : Radial => r.V i t :=
  (measurable_pi_apply t).comp ((measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_snd.comp RadTransfer.measurable_obs)))

theorem measurable_fus (a : CircleWord) : Measurable (fus a) := by
  refine measurable_of_mem (fun t => ?_) (fun i t => ?_) ?_ (fus_mem a)
  · have : (fun x => (fus a x).W t) = fun x => if x ∈ Cset then x.W t else 0 := by
      funext x; unfold fus; split_ifs <;> rfl
    rw [this]; exact (measurable_W t).ite measurableSet_Cset measurable_const
  · have : (fun x => (fus a x).V i t) = fun x => if x ∈ Cset then
        (if h : i < a.data.length then x.V 0 t - a.offset ⟨i, h⟩ else 0) else 0 := by
      funext x
      unfold fus
      split_ifs with h1 h2
      · exact fusV_idx a (x.V 0) ⟨i, h2⟩ t
      · exact congrFun (fusV_zero a (x.V 0) (not_lt.1 h2)) t
      · rfl
    rw [this]
    refine Measurable.ite measurableSet_Cset ?_ measurable_const
    split_ifs
    · exact (measurable_V 0 t).sub_const _
    · exact measurable_const
  · have : (fun x => (fus a x).life) = fun x => if x ∈ Cset then x.life else ⊤ := by
      funext x; unfold fus; split_ifs <;> rfl
    rw [this]; exact OneUnique.measurable_life.ite measurableSet_Cset measurable_const

/-- The map on pasts. -/
def fusP (a : CircleWord) (h : Hist) : Hist := (h.1, fusV a (h.2.1 0), h.2.2)

theorem past_fusR (a : CircleWord) (f : Radial) (t : ℝ≥0) :
    (fusR a f).past t = fusP a (f.past t) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  exact (fusV_comp a (f.V 0) (fun s => min t s) i).symm

theorem measurable_fusP (a : CircleWord) : Measurable (fusP a) := by
  refine measurable_fst.prodMk (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
  refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
  show Measurable fun x : Hist => fusV a (x.2.1 0) i s
  unfold fusV
  split_ifs
  · exact ((measurable_pi_apply s).comp ((measurable_pi_apply 0).comp
      (measurable_fst.comp measurable_snd))).sub_const _
  · exact measurable_const

/-! ### The gaps and the equations -/

theorem gap_fusR (a : CircleWord) (f : Radial) (i : a.Idx) : (fusR a f).gap a i = f.oneGap := by
  funext t
  show fusV a (f.V 0) i.val t + a.offset i - f.W t = f.V 0 t - f.W t
  rw [fusV_idx]; ring

theorem sum_gap_fusR (a : CircleWord) (f : Radial) (t : ℝ≥0) :
    ∑ i, a.ρ i * cotInt ((fusR a f).gap a i) t = a.total * cotInt f.oneGap t := by
  simp only [gap_fusR]
  rw [← Finset.sum_mul]; rfl

theorem one_gap (f : Radial) (w v ρ : ℝ) (i : (CircleWord.one w v ρ).Idx) :
    f.gap (.one w v ρ) i = f.oneGap := by
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hi
  funext t
  show f.V 0 t + 2 * π * ((0 : ℤ) : ℝ) - f.W t = f.V 0 t - f.W t
  simp

/-- The label of a word with one force. -/
def i1 (w v ρ : ℝ) : (CircleWord.one w v ρ).Idx := (0 : Fin 1)

theorem one_sum (w v ρ : ℝ) (F : (CircleWord.one w v ρ).Idx → ℝ) : ∑ i, F i = F (i1 w v ρ) :=
  Fin.sum_univ_one (f := (F : Fin 1 → ℝ))

theorem one_total (w v ρ : ℝ) : (CircleWord.one w v ρ).total = ρ := one_sum w v ρ _

theorem one_legal {w x ρ : ℝ} (hx : x ∈ Icc 0 (2 * π)) (hρ : -2 < ρ) :
    (CircleWord.one w (w + x) ρ).legal := by
  have hg : ∀ i, (CircleWord.one w (w + x) ρ).gap i = x := fun i => by
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    show w + x + 2 * π * ((0 : ℤ) : ℝ) - w = x
    simp
  have hr : ∀ i, (CircleWord.one w (w + x) ρ).ρ i = ρ := fun i => by
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi; rfl
  refine ⟨⟨fun i j _ => by rw [hg, hg], fun i => by rw [hg]; exact hx⟩, fun y _ => ?_⟩
  simp only [hg, hr]
  constructor <;> rw [one_sum] <;> split_ifs <;> linarith

/-- The equations of the fused word from the equations of one force. -/
theorem solves_fusR (hb0 : ∀ i, b.gap i = 0) (hc : -2 < b.total) {f : Radial} {B : Angle}
    (hl : f.life = ⊤) (hs : f.solves q μ (.one b.w (b.w + 0) b.total) B) :
    (fusR b f).solves q μ b B := by
  have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ f.life := fun t => by rw [hl]; exact le_top
  have hgI : ∀ t, f.oneGap t ∈ Icc 0 (2 * π) := fun t => by
    have h1 := (hs.2 t (hle t)).1.2 (N21_1Pair.cutLabel f _ t (i1 _ _ _))
    rwa [N21_1Pair.cutLabel_gap, one_gap] at h1
  have hcut : ∀ t (i : b.Idx), ((fusR b f).atCut b t).gap (N21_1Pair.cutLabel _ b t i) =
      f.oneGap t := fun t i => by rw [N21_1Pair.cutLabel_gap, gap_fusR]
  have hcut' : ∀ t (i : ((fusR b f).atCut b t).Idx), ((fusR b f).atCut b t).gap i = f.oneGap t :=
    fun t i => by
      have := hcut t ((N21_1Pair.cutLabel (fusR b f) b t).symm i)
      rwa [Equiv.apply_symm_apply] at this
  have htot : ∀ t, ((fusR b f).atCut b t).total = b.total := fun t =>
    (sib_atCut (sib_refl b) _ t).total_eq
  refine ⟨⟨hs.1.1, continuous_fusV b (hs.1.2.1 0), fun i hi => fusV_zero b _ hi, fun t ht => ?_⟩,
    fun t _ => ⟨⟨fun i j _ => ?_, fun i => ?_⟩, ?_, fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · exact absurd (show f.life ≤ (t : ℝ≥0∞) from ht) (by rw [hl]; simp)
  · rw [hcut', hcut']
  · rw [hcut']; exact hgI t
  · refine iff_of_false ?_ (by show ¬ (t : ℝ≥0∞) = f.life; rw [hl]; exact ENNReal.coe_ne_top)
    have hat : ∀ x, ((fusR b f).atCut b t).atGap x = if f.oneGap t = x then b.total else 0 := by
      intro x
      unfold CircleWord.atGap
      simp only [hcut']
      split_ifs
      · exact htot t
      · simp
    rintro (h | h) <;> rw [hat] at h <;> split_ifs at h <;> linarith
  · rw [gap_fusR]
    have := ((hs.2 t (hle t)).2.2.1 (i1 _ _ _)).1
    rwa [one_gap] at this
  · have h1 := ((hs.2 t (hle t)).2.2.1 (i1 _ _ _)).2
    rw [one_gap] at h1
    have h1' : f.V 0 t = b.w + 0 + cotInt f.oneGap t := h1
    have h2 : b.v i + b.offset i - b.w = 0 := hb0 i
    rw [gap_fusR]
    show fusV b (f.V 0) i.val t = _
    rw [fusV_idx, h1']; linarith
  · have h1 := (hs.2 t (hle t)).2.2.2
    rw [one_sum, one_gap] at h1
    rw [sum_gap_fusR]
    exact h1

/-- **The law of a fused word.** -/
theorem radial_fused (hq : 0 < q) (hb : b.ordered) (hb0 : ∀ i, b.gap i = 0) (hc : -2 < b.total) :
    radial q μ b = (OneRadial q b.total μ b.w 0).map (fus b) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨e, he, hcl⟩ := exists_cls (one_legal (w := b.w) h0 hc)
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
    N21_1Pair.exists_radialCode_experiment (μ := μ) hq hcl.ord (hcl.not_killed he)
  have hY : ∀ c, fus b (X c) = fusR b (X c) := fun c => fus_eq b (hXc c)
  have h2 : RadialLaw q μ b ((OneRadial q b.total μ b.w 0).map (fus b)) := by
    refine ⟨⟨_, inferInstance, P⟩, F, fun c => fus b (X c), N21_1Pair.codeNoise,
      ⟨hP, (measurable_fus b).comp hX.2.1, hX.2.2.1, fun t => ?_, ?_⟩, ?_, ?_⟩
    · have e1 : (fun c => (fus b (X c)).past t) = fusP b ∘ fun c => (X c).past t := by
        funext c; rw [hY]; exact past_fusR b (X c) t
      show Measurable[F t] fun c => (fus b (X c)).past t
      rw [e1]
      exact (measurable_fusP b).comp (hX.2.2.2.1 t)
    · filter_upwards [hX.2.2.2.2] with c hs
      rw [hY]
      exact solves_fusR hb0 hc (life_eq_top he hcl hs (N21_1Pair.codeNoise_zero c)) hs
    · exact ((measurable_fus b).comp hX.2.1).aemeasurable
    · unfold OneRadial
      rw [← hL, Measure.map_map (measurable_fus b) hX.2.1]; rfl
  exact (N21_1Pair.existsUnique_radialLaw_all hq hb).unique
    (Classical.epsilon_spec (N21_1Pair.existsUnique_radialLaw_all hq hb).exists) h2

/-- One force started at the driver is continuous of infinite life. -/
theorem ae_one_mem (hq : 0 < q) {c w x : ℝ} (hc : -2 < c) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ f ∂OneRadial q c μ w x, f.life = ⊤ ∧ f ∈ Cset ∧ f.valid := by
  obtain ⟨e, he, hcl⟩ := exists_cls (one_legal (w := w) hx hc)
  filter_upwards [ae_good (μ := μ) hq he hcl] with f hf
  exact ⟨hf.1.life, ⟨hf.1.contW, hf.1.contV⟩, hf.1.valid⟩

theorem tip_fus (a : CircleWord) {f : Radial} (hf : f ∈ Cset) : (fus a f).tip = f.tip := by
  rw [fus_eq a hf]; rfl

/-- The limit of the tip in terms of a measurable event. -/
theorem ae_tip_fused (hq : 0 < q) (hε : 0 < ε) (hb : Cls a ε b) (hb0 : ∀ i, b.gap i = 0)
    (hc : -2 < a.total) : ∀ᵐ r ∂radial q μ b, Tendsto r.tip atTop (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hbc : -2 < b.total := by rw [hb.sib.total_eq]; exact hc
  -- transfer through events of small tips
  have hEv : ∀ k : ℕ, ∀ᵐ r ∂radial q μ b, r ∈ N20_1.tipBoundEvent (1 / ((k : ℝ) + 2)) := by
    intro k
    rw [radial_fused hq hb.ord hb0 hbc]
    refine (ae_map_iff (measurable_fus b).aemeasurable (N20_1.measurableSet_tipBoundEvent _)).2 ?_
    filter_upwards [ae_one_mem (μ := μ) hq hbc h0,
      N20_1.n20_1_radial q b.total μ hq hbc b.w 0 h0] with f hf hft
    have hv : ∀ t : ℝ≥0, diskGenerated f.W t := fun t =>
      hf.2.2.2 t (by rw [hf.1]; exact ENNReal.coe_lt_top)
    have hW : (fus b f).W = f.W := by rw [fus_eq b hf.2.1]; rfl
    refine N20_1.tipBoundEvent_of_eventually (by rw [hW]; exact hf.2.1.1)
      (fun t => by rw [hW]; exact hv t) ?_
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hft.1).eventually
      (Iic_mem_nhds (show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity))
    filter_upwards [h1] with t ht
    rw [tip_fus b hf.2.1]; exact ht
  filter_upwards [ae_all_iff.2 hEv, ae_good (μ := μ) hq hε hb] with r hr hg
  refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_order.2 ⟨fun x hx =>
    Eventually.of_forall fun t => hx.trans_le (norm_nonneg _), fun x hx => ?_⟩)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
  have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by gcongr; linarith
  obtain ⟨N, hN⟩ := norm_tip_le_of_mem_Ev hg.1.contW hg.1.valid hg.1.life (hr k).1
  filter_upwards [eventually_ge_atTop (N : ℝ≥0)] with t ht
  exact ((hN t ht).trans h1).trans_lt hk

end IGBlueprint.Lib.N35_2Fin
