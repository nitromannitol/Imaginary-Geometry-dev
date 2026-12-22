import IGBlueprint.Lib.N40_2RepNull
import IGBlueprint.Lib.N40_2RepThetaB
import IGBlueprint.Lib.N40_2RepTiltB
import IGBlueprint.Lib.N40_2RepTurnB

/-!
# Node 40.2, repaired form: the twin of a pair

A function `f` in the plane and an integer `m` carry the pair `(y,b)` to its twin `tau m Θ (y,b)`: the word and the driver
turn by `2πm`, and the disk field moves by `f` read in the chart and by `-m r`. `exists_twin`: off one null set the path of
the twin is regular, and it is the turned path of the pair until the ray meets the support of `f`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N20_0 (exteriorTipM measurable_exteriorTipM)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ} {y : St}
  {e : PlaneRay} {d : Radial} {f : ℂ → ℝ} {Θ : St → DiskField}

/-- The turned state. -/
def twS (m : ℤ) (y : St) : St :=
  (fun t => y.1 t - 2 * π * m, y.2.1, y.2.2.1, y.2.2.2.1, tw (2 * π * m) y.2.2.2.2)

/-- The twin of a pair. -/
def tau (p : Seed) (m : ℤ) (Θ : St → DiskField) (x : St × DiskField) : St × DiskField :=
  (twS m x.1, shift (x.2 + Θ x.1) (-(m * p.r)))

theorem measurable_optMap {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {g : α → β} (hg : Measurable g) :
    Measurable (Option.map g) := by
  refine measurable_generateFrom ?_
  rintro t (rfl | ⟨s, hs, rfl⟩)
  · have e : Option.map g ⁻¹' {none} = {none} := by ext o; cases o <;> simp
    rw [e]; exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · have e : Option.map g ⁻¹' (some '' s) = some '' (g ⁻¹' s) := by ext o; cases o <;> simp
    rw [e]; exact MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, hg hs, rfl⟩)

theorem measurable_tw (c : ℝ) : Measurable (tw c) := by
  have h1 : Measurable fun x : ℝ × ℝ × ℤ => (x.1 + c, x.2) := (measurable_fst.add_const c).prodMk measurable_snd
  refine measurable_comap_iff.2 ((RMk.measurable_cw.add_const c).prodMk ?_)
  refine N30_2Rec.measurable_list_of fun i => ?_
  have e : (fun a : CircleWord => ((tw c a).data)[i]?) =
      (Option.map fun x : ℝ × ℝ × ℤ => (x.1 + c, x.2)) ∘ fun a : CircleWord => a.data[i]? := by
    funext a; simp [tw]
  rw [e]
  exact (measurable_optMap h1).comp (RMk.measurable_getElem i)

theorem measurable_twS (m : ℤ) : Measurable (twS m) :=
  (Measurable.of_eval fun t => ((measurable_pi_apply t).comp measurable_fst).sub_const _).prodMk
    (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd.fst.prodMk
      ((measurable_tw _).comp measurable_snd.snd.snd.snd))))

theorem measurable_tau (m : ℤ) (hΘ : Measurable Θ) : Measurable (tau p m Θ) := by
  refine ((measurable_twS m).comp measurable_fst).prodMk ((measurable_shiftD _).comp ?_)
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  exact ((N25_2.measurable_eval φ).comp measurable_snd).add ((N25_2.measurable_eval φ).comp (hΘ.comp measurable_fst))

/-! ### The distance from the support -/

/-- The path `η` keeps the distance `1/(n+1)` from `A` at the rational times up to `t`. -/
def clr (A : Set ℂ) (n : ℕ) (t : ℝ) (η : ℝ → ℂ) : Prop :=
  ∀ q : ℚ, (q : ℝ) ≤ t → η q ∉ thickening (((n : ℝ) + 1)⁻¹) A

theorem measurableSet_clr {α : Type} [MeasurableSpace α] (A : Set ℂ) (n : ℕ) {t : α → ℝ} {η : α → ℝ → ℂ}
    (ht : Measurable t) (hη : Measurable η) : MeasurableSet {x | clr A n (t x) (η x)} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun q => Measurable.imp
    (measurableSet_setOfPred.1 (measurableSet_le measurable_const ht)) (measurableSet_setOfPred.1 ?_))
  exact ((measurable_pi_apply (q : ℝ)).comp hη) isOpen_thickening.measurableSet.compl

theorem disjoint_of_clr (h : e.generated) {A : Set ℂ} {n : ℕ} {t : ℝ} (hc : clr A n t e.η) :
    Disjoint A (e.trace t) := by
  have hη := (N20_0.continuous_of_generated h).2
  have hn : IsClosed (thickening (((n : ℝ) + 1)⁻¹) A)ᶜ := isOpen_thickening.isClosed_compl
  have h1 : ∀ s ≤ t, e.η s ∈ (thickening (((n : ℝ) + 1)⁻¹) A)ᶜ := by
    have hlt : Iio t ⊆ e.η ⁻¹' (thickening (((n : ℝ) + 1)⁻¹) A)ᶜ := by
      refine (Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter isOpen_Iio).trans
        (closure_minimal ?_ (hn.preimage hη))
      rintro _ ⟨h2, q, rfl⟩
      exact hc q (le_of_lt h2)
    intro s hs
    have h3 : s ∈ closure (Iio t) := by rw [closure_Iio]; exact hs
    exact closure_minimal hlt (hn.preimage hη) h3
  have h0 : (0:ℂ) ∈ (thickening (((n : ℝ) + 1)⁻¹) A)ᶜ :=
    hn.mem_of_tendsto (h 0).1 ((eventually_le_atBot t).mono h1)
  refine disjoint_right.2 ?_
  rintro z (rfl | ⟨s, hs, rfl⟩) hz
  · exact h0 (self_subset_thickening (by positivity) _ hz)
  · exact h1 s hs (self_subset_thickening (by positivity) _ hz)

theorem exists_clr (h : e.generated) {A : Set ℂ} (hA : IsCompact A) {t : ℝ} (hd : Disjoint A (e.trace t)) :
    ∃ n, clr A n t e.η := by
  obtain ⟨δ, hδ, h3⟩ := hA.exists_thickening_subset_open (isClosed_tr h t).isOpen_compl
    fun z hz => hd.notMem_of_mem_left hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun q hq h4 => ?_⟩
  exact h3 (thickening_mono (by rw [one_div] at hn; exact hn.le) _ h4) (mem_insert_of_mem _ ⟨q, hq, rfl⟩)

/-! ### The null set -/

/-- The path of the twin is regular and agrees with the turned path at the rational times before the support. -/
def Fol (F : CircleWord → DiskField → Radial) (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (A : Set ℂ) (m : ℤ)
    (Θ : St → DiskField) (x : St × DiskField) : Prop :=
  tau p m Θ x ∉ badF F S j ∧ ∀ (q : ℚ) (n : ℕ),
    clr A n (x.1.2.2.1 + ((q : ℝ).toNNReal : ℝ)) (extC j x.1 (radC (F x.1.2.2.2.2 x.2))).2.2 →
      (F (tau p m Θ x).1.2.2.2.2 (tau p m Θ x).2).W (q : ℝ).toNNReal =
        (F x.1.2.2.2.2 x.2).W (q : ℝ).toNNReal + 2 * π * m ∧
      ∀ i : Fin S.length, (F (tau p m Θ x).1.2.2.2.2 (tau p m Θ x).2).V i (q : ℝ).toNNReal =
        (F x.1.2.2.2.2 x.2).V i (q : ℝ).toNNReal + 2 * π * m

theorem measurableSet_fol (hF : Choice p F) (hΘ : Measurable Θ) (A : Set ℂ) (m : ℤ) :
    MeasurableSet {x | Fol F p S j A m Θ x} := by
  have h1 := measurable_rawF hF
  have h2 := h1.comp (measurable_tau (p := p) m hΘ)
  have h3 := measurable_extC j (measurable_fst (α := St) (β := DiskField)) h1
  refine MeasurableSet.inter ((measurable_tau m hΘ) (measurableSet_badF hF)).compl
    (measurableSet_setOfPred.2 (Measurable.forall fun q => Measurable.forall fun n => Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_clr A n (measurable_fst.snd.snd.fst.add_const _) h3.snd.snd))
      (measurableSet_setOfPred.1 (MeasurableSet.inter ?_ (measurableSet_setOfPred.2 (Measurable.forall fun i =>
        measurableSet_setOfPred.1 ?_))))))
  · exact measurableSet_eq_fun ((N21_2Fin.measurable_radW _).comp h2)
      (((N21_2Fin.measurable_radW _).comp h1).add_const _)
  · exact measurableSet_eq_fun ((N21_2Fin.measurable_radV _ _).comp h2)
      (((N21_2Fin.measurable_radV _ _).comp h1).add_const _)

/-- The states which keep away from the support, with a twin which does not follow. -/
def loose (F : CircleWord → DiskField → Radial) (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (A : Set ℂ) (m : ℤ)
    (Θ : St → DiskField) : Set (St × DiskField) :=
  {x | (∃ n, clr A n x.1.2.2.1 (exteriorTipM x.1.1)) ∧ ¬ Fol F p S j A m Θ x}

theorem Held.tip_eq (h : Held S j y e) {t : ℝ} (ht : t ≤ y.2.2.1) : exteriorTipM y.1 t = e.η t :=
  N20_0.exteriorTipM_of_prefix h.gen h.contU fun r hr => by rw [h.U, min_eq_left (hr.trans ht)]

theorem Held.clr_iff (h : Held S j y e) (A : Set ℂ) (n : ℕ) :
    clr A n y.2.2.1 (exteriorTipM y.1) ↔ clr A n y.2.2.1 e.η :=
  forall_congr' fun q => imp_congr_right fun hq => by rw [h.tip_eq hq]

theorem nul_loose (hF : Choice p F) (hp : p.sector K) (hs : Stage p S j θ) (hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) (hΘ : Measurable Θ)
    (hΘ' : ∀ (y : St) (e : PlaneRay), Held S j y e → Θ y = regular dWin (lft e y.2.2.1 f)) (m : ℤ) :
    Nul p S j (loose F p S j (tsupport f) m Θ) := by
  have hq : 0 < p.q := hp.2.2.1.1
  refine ⟨MeasurableSet.inter ?_ (measurableSet_fol hF hΘ _ m).compl, fun y ⟨e, hy⟩ => ?_⟩
  · exact measurableSet_setOfPred.2 (Measurable.exists fun n => measurableSet_setOfPred.1
      (measurableSet_clr _ n measurable_fst.snd.snd.fst (measurable_tipOf measurable_fst.fst)))
  by_cases hd : Disjoint (tsupport f) (e.trace y.2.2.1)
  swap
  · refine ae_of_all _ fun b hb => hd ?_
    obtain ⟨n, hn⟩ := hb.1
    exact disjoint_of_clr hy.gen ((hy.clr_iff _ n).1 hn)
  let φ : zsSub (dWin : Set ℂ) := ⟨lft e y.2.2.1 f, lifted_mem hy.gen hfs hfc hd⟩
  set a := y.2.2.2.2 with ha
  have hS := hy.shp
  have ho : a.ordered := hy.ord
  have hj := hs.shp.lt
  have hf' : ∀ᵐ d ∂rlaw p a, Fine d := (hs.ae_from hp hS ho).mono fun d hd => hd.fine
  have hS' : shape (tw (2 * π * m) a) = S := (shape_tw _ _).trans hS
  have k0 := hs.ae_bad hp hF hS ho
  have k1 := hs.ae_bad hp hF hS' (ordered_tw.2 ho)
  rw [fieldLaw_tw hq hs hS] at k1
  have k2 := quasi' hq ho hf' φ (ae_of_ae_map (measurable_shiftD _).aemeasurable k1)
  have k3 := quasi' hq ho hf' φ (turn_read hF hp hs hS ho m)
  filter_upwards [k0, k2, k3, tilt_agree hF hp hs hS ho φ] with b h0 h2 h3 h4 hb
  refine hb.2 ?_
  have hfr := from_of hS h0.1 h0.2.1 h0.2.2
  have ht : tau p m Θ (y, b) = (twS m y, shift (b + regular dWin φ.1) (-(m * p.r))) := by
    unfold tau; rw [hΘ' y e hy]
  refine ⟨?_, fun q n hc => ?_⟩
  · rw [ht]; exact not_not.2 h2
  · have e1 : (extC j y (radC (F a b))).2.2 = (glued j e y.2.2.1 (F a b)).η := by
      rw [radC_of_mem hfr.reg.cont, hy.extC_eq hfr]; rfl
    have hc' : clr (tsupport f) n (y.2.2.1 + ((q : ℝ).toNNReal : ℝ)) (glued j e y.2.2.1 (F a b)).η := e1 ▸ hc
    have h5 := h4.2 _ (trace_lft hy hj hfr hfc (disjoint_of_clr (hy.glued_gen hfr) hc')).2 _ le_rfl
    rw [ht]
    show (F (tw (2 * π * m) a) _).W _ = _ ∧ ∀ i : Fin S.length, (F (tw (2 * π * m) a) _).V i _ = _
    rw [h3]
    refine ⟨?_, fun i => ?_⟩
    · show (F a _).W _ + _ = _
      rw [h5.1]
    · rw [turnA_V i.2, h5.2 i]

/-- **The twin follows the pair until the ray meets the support.** -/
theorem follow (hy : Held S j y e) {b : DiskField} (hfr : From S j y.2.2.2.2 (F y.2.2.2.2 b))
    (hfc : HasCompactSupport f) {m : ℤ} (hN : (y, b) ∉ loose F p S j (tsupport f) m Θ)
    (hd : Disjoint (tsupport f) (e.trace y.2.2.1)) :
    From S j (tw (2 * π * m) y.2.2.2.2) (F (tau p m Θ (y, b)).1.2.2.2.2 (tau p m Θ (y, b)).2) ∧
    ∀ t : ℝ≥0, Disjoint (tsupport f) ((glued j e y.2.2.1 (F y.2.2.2.2 b)).trace (y.2.2.1 + t)) → ∀ s ≤ t,
      (F (tau p m Θ (y, b)).1.2.2.2.2 (tau p m Θ (y, b)).2).W s = (F y.2.2.2.2 b).W s + 2 * π * m ∧
      ∀ i < S.length, (F (tau p m Θ (y, b)).1.2.2.2.2 (tau p m Θ (y, b)).2).V i s = (F y.2.2.2.2 b).V i s + 2 * π * m := by
  have hS' : shape (tw (2 * π * m) y.2.2.2.2) = S := (shape_tw _ _).trans hy.shp
  obtain ⟨n, hn⟩ := exists_clr hy.gen hfc hd
  have h1 : Fol F p S j (tsupport f) m Θ (y, b) := by
    by_contra h; exact hN ⟨⟨n, (hy.clr_iff _ n).2 hn⟩, h⟩
  obtain ⟨h2, h3⟩ := h1
  obtain ⟨g1, g2, g3⟩ := not_not.1 h2
  have hfr' : From S j (tw (2 * π * m) y.2.2.2.2) (F (tau p m Θ (y, b)).1.2.2.2.2 (tau p m Θ (y, b)).2) := from_of hS' g1 g2 g3
  have hg := hy.glued_gen hfr
  have e1 : (extC j y (radC (F y.2.2.2.2 b))).2.2 = (glued j e y.2.2.1 (F y.2.2.2.2 b)).η := by
    rw [radC_of_mem hfr.reg.cont, hy.extC_eq hfr]; rfl
  refine ⟨hfr', fun t ht => ?_⟩
  have hc (q : ℚ) (hqt : (q : ℝ).toNNReal ≤ t) : ∃ n, clr (tsupport f) n (y.2.2.1 + ((q : ℝ).toNNReal : ℝ))
      (extC j y (radC (F y.2.2.2.2 b))).2.2 := by
    have hqt' : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast hqt
    rw [e1]
    exact exists_clr hg hfc (ht.mono_right (insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith)))))
  have key (q : ℚ) (hqt : (q : ℝ).toNNReal ≤ t) := h3 q (hc q hqt).choose (hc q hqt).choose_spec
  have k1 := eq_upto (hfr.reg.cont.1.add_const (2 * π * m)) hfr'.reg.cont.1 (t := t) fun q hqt => (key q hqt).1
  have k2 (i : ℕ) (hi : i < S.length) := eq_upto ((hfr.reg.cont.2 i).add_const (2 * π * m)) (hfr'.reg.cont.2 i) (t := t)
    fun q hqt => (key q hqt).2 ⟨i, hi⟩
  exact fun s hs => ⟨k1 s hs, fun i hi => k2 i hi s hs⟩

end IGBlueprint.Lib.N40_2Rep
