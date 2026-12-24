import IGBlueprint.Lib.N78_DecMon
import IGBlueprint.Lib.N77_1FinMixAna

/-! Node 78.1, the true marks: the coding of the chart, of the logarithms and of the bits by projections of Borel sets. The parameter is the pair of
lines, the code of the chart on the closed disc, and the starting values of the two logarithms. -/

set_option autoImplicit false
noncomputable section
attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Piece.GADisk (Maps Ball DiskGood fval clamp)

attribute [local instance] Piece.GACross.sph_borel CurveBorel.sphMetric CurveBorel.sph_secondCountable

scoped instance mapsStd : StandardBorelSpace Maps := Piece.GADisk.maps_standard

/-- Paths in the plane. -/
abbrev Pth := C(unitInterval, ℂ)
scoped instance pthSigma : MeasurableSpace Pth := borel _
scoped instance pthBorel : BorelSpace Pth := ⟨rfl⟩

/-- The path as a function on the line. -/
def ptv (c : Pth) (s : ℝ) : ℂ := c (projIcc 0 1 zero_le_one s)

theorem ptv_cont (c : Pth) : Continuous (ptv c) := c.continuous.comp continuous_projIcc

theorem m_ptv (s : ℝ) : Measurable fun c : Pth => ptv c s := (ContinuousEvalConst.continuous_eval_const _).measurable

theorem ptv_mk {γ : ℝ → ℂ} (h : ContinuousOn γ (Icc 0 1)) : ∃ c : Pth, ∀ s ∈ Icc (0 : ℝ) 1, ptv c s = γ s := by
  refine ⟨⟨fun s => γ s, h.comp_continuous continuous_subtype_val fun s => s.2⟩, fun s hs => ?_⟩
  show γ (projIcc (0 : ℝ) 1 zero_le_one s) = γ s
  rw [projIcc_of_mem zero_le_one hs]

/-! ### The code of the chart -/

/-- The code of the chart of the region of two lines. -/
def codeOf (m : Curve × Curve) : Maps := Classical.epsilon fun φ => DiskGood Prod.fst Prod.snd m φ

/-- The edge in the code. -/
def edgeC (φ : Maps) (y : ℝ) : Sph := φ (clamp (cis y))

section
variable {e : Exp} {m : Curve × Curve}

theorem code_good (h : Fine e m) : DiskGood Prod.fst Prod.snd m (codeOf m) := by
  obtain ⟨φ, hφ, -⟩ := disk_code h.pole_mem (disk_spec h)
  exact Classical.epsilon_spec (p := fun φ => DiskGood Prod.fst Prod.snd m φ) ⟨φ, hφ⟩

theorem code_only (h : Fine e m) (φ : Maps) : DiskGood Prod.fst Prod.snd m φ ↔ φ = codeOf m :=
  ⟨fun hφ => Piece.GARing.diskGood_unique h.pole_mem hφ (code_good h), fun he => he ▸ code_good h⟩

theorem code_eval (h : Fine e m) (w : Ball) : codeOf m w = (bare e m).diskChart (pt (w : ℂ)) := by
  obtain ⟨φ, hφ, he⟩ := disk_code h.pole_mem (disk_spec h)
  rw [← (code_only h φ).1 hφ]
  exact he w

theorem code_edge (h : Fine e m) (y : ℝ) : edgeC (codeOf m) y = edge e m y := by
  unfold edgeC edge
  rw [code_eval h, Piece.GADisk.clamp_of_mem (mem_closedBall_zero_iff.2 (norm_cis y).le)]

theorem code_val (h : Fine e m) {z : ℂ} (hz : ‖z‖ ≤ 1) : fval (codeOf m) z = localCoord (bare e m).diskChart z := by
  unfold fval
  rw [code_eval h, Piece.GADisk.clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  rfl

end

/-! ### Measurability of the evaluations -/

theorem m_clamp : Measurable clamp := by
  classical
  have : clamp = fun z => if h : z ∈ closedBall (0 : ℂ) 1 then (⟨z, h⟩ : Ball) else ⟨0, mem_closedBall_self zero_le_one⟩ := by
    funext z; unfold clamp; congr
  rw [this]
  exact Measurable.dite (s := closedBall (0 : ℂ) 1) measurable_id measurable_const isClosed_closedBall.measurableSet

theorem m_eval : Measurable fun w : Maps × ℂ => w.1 (clamp w.2) := by
  have h : Continuous fun w : Maps × Ball => w.1 w.2 := continuous_eval
  exact h.measurable.comp (measurable_fst.prodMk (m_clamp.comp measurable_snd))

theorem m_edgeC : Measurable fun w : Maps × ℝ => edgeC w.1 w.2 :=
  m_eval.comp (measurable_fst.prodMk (continuous_cis.measurable.comp measurable_snd))

theorem m_value : Measurable value := N1_1.measurable_value

theorem m_line (j : Bool) : Measurable fun w : (Curve × Curve) × ℝ => (lineOf w.1 j).run w.2 := by
  cases j
  · exact Piece.GACross.measurable_run.comp (measurable_fst.fst.prodMk measurable_snd)
  · exact Piece.GACross.measurable_run.comp (measurable_fst.snd.prodMk measurable_snd)

theorem m_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x = g x := measurableSet_setOfPred.1 (measurableSet_eq_fun hf hg)

theorem m_lt {X : Type} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x < g x := measurableSet_setOfPred.1 (measurableSet_lt hf hg)

theorem m_mem {X : Type} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable fun x => f x ∈ S := measurableSet_setOfPred.1 (hf hS)

theorem m_cert (dir : Bool) (c d : ℝ) : Measurable fun q : ℚ → ℝ => Cert dir c d q := by
  unfold Cert
  refine .forall fun a => .forall fun b => measurable_const.imp (measurable_const.imp (measurable_const.imp ?_))
  cases dir
  · exact m_lt (measurable_pi_apply b) (measurable_pi_apply a)
  · exact m_lt (measurable_pi_apply a) (measurable_pi_apply b)

/-! ### The logarithm of the edge -/

/-- `w` is the logarithm of the edge at the angle `y`, read from the code. -/
def ELog (x : (Maps × ℝ) × ℂ) : Prop :=
  edgeC x.1.1 x.1.2 ≠ pole ∧ ∃ c : Pth, (ptv c 0).im = 0 ∧ (∀ s : ℚ, 0 < (s : ℝ) → (s : ℝ) < 1 →
    Complex.exp (ptv c s) * ((s : ℝ) * cis x.1.2) = fval x.1.1 ((s : ℝ) * cis x.1.2)) ∧ (x.1.2 : ℂ) * Complex.I + ptv c 1 = x.2

theorem ana_ELog : Ana ELog := by
  refine Ana.and (.of_meas ?_) (Ana.ex (P := fun z : ((Maps × ℝ) × ℂ) × Pth => (ptv z.2 0).im = 0 ∧ (∀ s : ℚ, 0 < (s : ℝ) → (s : ℝ) < 1 →
    Complex.exp (ptv z.2 s) * ((s : ℝ) * cis z.1.1.2) = fval z.1.1.1 ((s : ℝ) * cis z.1.1.2)) ∧ (z.1.1.2 : ℂ) * Complex.I + ptv z.2 1 = z.1.2) (.of_meas ?_))
  · exact (m_eq (m_edgeC.comp measurable_fst) measurable_const).not
  · have hc : ∀ s, Measurable fun z : ((Maps × ℝ) × ℂ) × Pth => ptv z.2 s := fun s => (m_ptv s).comp measurable_snd
    have hy : Measurable fun z : ((Maps × ℝ) × ℂ) × Pth => z.1.1.2 := measurable_fst.fst.snd
    have hcy : Measurable fun z : ((Maps × ℝ) × ℂ) × Pth => cis z.1.1.2 := continuous_cis.measurable.comp hy
    refine (m_eq (Complex.measurable_im.comp (hc 0)) measurable_const).and (.and (.forall fun s => measurable_const.imp (measurable_const.imp (m_eq ?_ ?_)))
      (m_eq ?_ measurable_fst.snd))
    · exact (Complex.measurable_exp.comp (hc s)).mul (measurable_const.mul hcy)
    · exact m_value.comp (m_eval.comp (measurable_fst.fst.fst.prodMk (measurable_const.mul hcy)))
    · exact ((Complex.measurable_ofReal.comp hy).mul measurable_const).add (hc 1)

/-- Two continuous functions on an open interval which agree at its rational points agree. -/
theorem rat_eq {f g : ℝ → ℂ} (hf : ContinuousOn f (Ioo 0 1)) (hg : ContinuousOn g (Ioo 0 1))
    (h : ∀ s : ℚ, 0 < (s : ℝ) → (s : ℝ) < 1 → f s = g s) : ∀ s ∈ Ioo (0 : ℝ) 1, f s = g s := by
  have hd : Ioo (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter isOpen_Ioo
  have h1 : EqOn f g (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
    rintro _ ⟨hs, s, rfl⟩
    exact h s hs.1 hs.2
  exact h1.of_subset_closure hf hg inter_subset_left hd

theorem elog_iff {e : Exp} {m : Curve × Curve} (h : Fine e m) (y : ℝ) (w : ℂ) :
    ELog ((codeOf m, y), w) ↔ edge e m y ≠ pole ∧ w = edgeLog e m y := by
  have hf := disk_spec h
  have hv : ∀ s ∈ Ioo (0 : ℝ) 1, fval (codeOf m) (s * cis y) = localCoord (bare e m).diskChart (s * cis y) := fun s hs =>
    code_val h (mem_ball_zero_iff.1 (rad_mem ⟨hs.1.le, hs.2⟩)).le
  constructor
  · rintro ⟨h1, c, h2, h3, h4⟩
    simp only [code_edge h] at h1
    refine ⟨h1, ?_⟩
    simp only at h3 h4
    rw [← h4]
    have hG : ContinuousOn (fun s : ℝ => localCoord (bare e m).diskChart (s * cis y)) (Ioo 0 1) := by
      refine (holo hf.ext (pole_reg h)).1.continuousOn.comp (f := fun s : ℝ => (s : ℂ) * cis y) (Continuous.continuousOn (by fun_prop)) fun s hs => ?_
      exact rad_mem ⟨hs.1.le, hs.2⟩
    have hL : ContinuousOn (fun s : ℝ => Complex.exp (ptv c s) * (s * cis y)) (Ioo 0 1) := by
      have := ptv_cont c
      exact Continuous.continuousOn (by fun_prop)
    refine edgeLog_unique h h1 (ptv_cont c).continuousOn h2 (rat_eq hL hG fun s hs1 hs2 => ?_)
    exact (h3 s hs1 hs2).trans (hv s ⟨hs1, hs2⟩)
  · rintro ⟨h1, rfl⟩
    obtain ⟨γ, hγ, h0, h2, h3⟩ := edgeLog_path h h1
    obtain ⟨c, hc⟩ := ptv_mk hγ
    refine ⟨by simp only [code_edge h]; exact h1, c, ?_, fun s hs1 hs2 => ?_, ?_⟩
    · rw [hc 0 ⟨le_rfl, zero_le_one⟩]; exact h0
    · simp only
      rw [hc s ⟨hs1.le, hs2.le⟩, hv s ⟨hs1, hs2⟩]
      exact h2 s ⟨hs1, hs2⟩
    · simp only
      rw [hc 1 ⟨zero_le_one, le_rfl⟩]; exact h3

/-! ### The logarithm of a line -/

/-- `v` is the logarithm of line `j` at the time `t`, when its value at the time `μ` is `U`. -/
def VLog (μ : ℝ) (j : Bool) (x : ((Curve × Curve) × ℂ × ℝ) × ℂ) : Prop :=
  ∃ c : Pth, ptv c 0 = x.1.2.1 ∧ (∀ s : ℚ, 0 < (s : ℝ) → (s : ℝ) < 1 →
    Complex.exp (ptv c s) = value ((lineOf x.1.1 j).run ((1 - (s : ℝ)) * μ + s * x.1.2.2))) ∧ ptv c 1 = x.2

theorem ana_VLog (μ : ℝ) (j : Bool) : Ana (VLog μ j) := by
  refine Ana.ex (P := fun z : (((Curve × Curve) × ℂ × ℝ) × ℂ) × Pth => ptv z.2 0 = z.1.1.2.1 ∧ (∀ s : ℚ, 0 < (s : ℝ) → (s : ℝ) < 1 →
    Complex.exp (ptv z.2 s) = value ((lineOf z.1.1.1 j).run ((1 - (s : ℝ)) * μ + s * z.1.1.2.2))) ∧ ptv z.2 1 = z.1.2) (.of_meas ?_)
  have hc : ∀ s, Measurable fun z : (((Curve × Curve) × ℂ × ℝ) × ℂ) × Pth => ptv z.2 s := fun s => (m_ptv s).comp measurable_snd
  refine (m_eq (hc 0) measurable_fst.fst.snd.fst).and (.and (.forall fun s => measurable_const.imp (measurable_const.imp (m_eq (Complex.measurable_exp.comp (hc s)) ?_)))
    (m_eq (hc 1) measurable_fst.snd))
  exact m_value.comp ((m_line j).comp (measurable_fst.fst.fst.prodMk (measurable_const.add (measurable_const.mul measurable_fst.fst.snd.snd))))

theorem vlog_iff {e : Exp} {m : Curve × Curve} (h : Fine e m) (hs : Seen e m) (j : Bool) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (v : ℂ) :
    VLog (midTime e j) j ((m, edgeLog e m (baseAngle e m j), t), v) ↔ v = lineLift e m j t := by
  obtain ⟨h1, h2, h3⟩ := lift_spec h hs j
  have hm := h.mid_mem j
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * midTime e j + s * t ∈ Ico (0 : ℝ) 1 := fun s hs =>
    (convex_Ico (0 : ℝ) 1) ⟨hm.1.le, hm.2⟩ ht (by linarith [hs.2]) hs.1 (by ring)
  constructor
  · rintro ⟨c, h4, h5, h6⟩
    simp only at h4 h5 h6
    rw [← h6]
    refine lift_unique h hs j ht (ptv_cont c).continuousOn h4 ?_
    have hR : ContinuousOn (fun s : ℝ => value ((lineOf m j).run ((1 - s) * midTime e j + s * t))) (Icc 0 1) :=
      (line_cont h j).comp (Continuous.continuousOn (by fun_prop)) hmem
    have hL : Continuous fun s => Complex.exp (ptv c s) := Complex.continuous_exp.comp (ptv_cont c)
    have h7 := rat_eq hL.continuousOn (hR.mono Ioo_subset_Icc_self) h5
    have h8 := (show EqOn (fun s => Complex.exp (ptv c s)) _ (Ioo 0 1) from h7).of_subset_closure hL.continuousOn hR
      Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
    exact fun s hs => h8 hs
  · rintro rfl
    obtain ⟨c, hc⟩ := ptv_mk (γ := fun s => lineLift e m j ((1 - s) * midTime e j + s * t))
      (h1.comp (Continuous.continuousOn (by fun_prop)) hmem)
    refine ⟨c, ?_, fun s hs1 hs2 => ?_, ?_⟩
    · rw [hc 0 ⟨le_rfl, zero_le_one⟩]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact h3
    · rw [hc s ⟨hs1.le, hs2.le⟩]
      exact h2 _ (hmem s ⟨hs1.le, hs2.le⟩)
    · rw [hc 1 ⟨zero_le_one, le_rfl⟩]
      simp

/-! ### The bits -/

theorem ana_imp {X : Type} [MeasurableSpace X] {P : X → Prop} (c : Prop) (h : Ana P) : Ana fun x => c → P x := by
  by_cases hc : c
  · exact h.congr fun x => ⟨fun h _ => h, fun h => h hc⟩
  · exact (Ana.of_meas (P := fun _ : X => True) measurable_const).congr fun x => ⟨fun _ h => absurd h hc, fun _ => trivial⟩

/-- `RunBit`, read from the code. -/
def RunC (e : Exp) (dir j : Bool) (c d : ℝ) (x : (Curve × Curve) × Maps) : Prop :=
  ∃ q : ℚ → ℝ, Cert dir c d q ∧ ∀ a : ℚ, c < a → (a : ℝ) < d → q a ∈ e.arc j ∧ (lineOf x.1 j).run (q a) = edgeC x.2 a

theorem ana_RunC (e : Exp) (dir j : Bool) (c d : ℝ) : Ana (RunC e dir j c d) := by
  refine Ana.ex (P := fun z : ((Curve × Curve) × Maps) × (ℚ → ℝ) => Cert dir c d z.2 ∧ ∀ a : ℚ, c < a → (a : ℝ) < d →
    z.2 a ∈ e.arc j ∧ (lineOf z.1.1 j).run (z.2 a) = edgeC z.1.2 a) (.of_meas ?_)
  have hq : ∀ a, Measurable fun z : ((Curve × Curve) × Maps) × (ℚ → ℝ) => z.2 a := fun a => (measurable_pi_apply a).comp measurable_snd
  refine ((m_cert dir c d).comp measurable_snd).and (.forall fun a => measurable_const.imp (measurable_const.imp ((m_mem (hq a) measurableSet_Ioo).and (m_eq ?_ ?_))))
  · exact (m_line j).comp (measurable_fst.fst.prodMk (hq a))
  · exact m_edgeC.comp (measurable_fst.snd.prodMk measurable_const)

theorem runC_iff {e : Exp} {m : Curve × Curve} (h : Fine e m) (dir j : Bool) (c d : ℝ) : RunC e dir j c d (m, codeOf m) ↔ RunBit e m dir j c d := by
  unfold RunC RunBit
  simp only [code_edge h]

/-- `LogBit`, read from the code and the starting value. -/
def LogC (e : Exp) (dir j : Bool) (k : ℤ) (c d : ℝ) (x : (Curve × Curve) × Maps × ℂ) : Prop :=
  ∃ q : ℚ → ℝ, Cert dir c d q ∧ ∀ a : ℚ, c < a → (a : ℝ) < d → q a ∈ Ico (0 : ℝ) 1 ∧
    ∃ w : ℂ × ℂ, ELog ((x.2.1, (a : ℝ)), w.1) ∧ VLog (midTime e j) j ((x.1, x.2.2, q a), w.2) ∧
      w.1 = w.2 + (k : ℂ) * (fullTurn : ℂ) * Complex.I

theorem ana_LogC (e : Exp) (dir j : Bool) (k : ℤ) (c d : ℝ) : Ana (LogC e dir j k c d) := by
  refine Ana.ex (P := fun z : ((Curve × Curve) × Maps × ℂ) × (ℚ → ℝ) => Cert dir c d z.2 ∧ ∀ a : ℚ, c < a → (a : ℝ) < d → z.2 a ∈ Ico (0 : ℝ) 1 ∧
    ∃ w : ℂ × ℂ, ELog ((z.1.2.1, (a : ℝ)), w.1) ∧ VLog (midTime e j) j ((z.1.1, z.1.2.2, z.2 a), w.2) ∧
      w.1 = w.2 + (k : ℂ) * (fullTurn : ℂ) * Complex.I) ?_
  have hq : ∀ a, Measurable fun z : ((Curve × Curve) × Maps × ℂ) × (ℚ → ℝ) => z.2 a := fun a => (measurable_pi_apply a).comp measurable_snd
  refine Ana.and (.of_meas ((m_cert dir c d).comp measurable_snd)) (Ana.forall fun a => ana_imp _ (ana_imp _ (Ana.and (.of_meas (m_mem (hq a) measurableSet_Ico)) ?_)))
  refine Ana.ex (P := fun y : (((Curve × Curve) × Maps × ℂ) × (ℚ → ℝ)) × (ℂ × ℂ) => ELog ((y.1.1.2.1, (a : ℝ)), y.2.1) ∧
    VLog (midTime e j) j ((y.1.1.1, y.1.1.2.2, y.1.2 a), y.2.2) ∧ y.2.1 = y.2.2 + (k : ℂ) * (fullTurn : ℂ) * Complex.I) ?_
  refine Ana.and (ana_ELog.comp (f := fun y : (((Curve × Curve) × Maps × ℂ) × (ℚ → ℝ)) × (ℂ × ℂ) => ((y.1.1.2.1, (a : ℝ)), y.2.1)) ?_)
    (Ana.and ((ana_VLog (midTime e j) j).comp (f := fun y : (((Curve × Curve) × Maps × ℂ) × (ℚ → ℝ)) × (ℂ × ℂ) => ((y.1.1.1, y.1.1.2.2, y.1.2 a), y.2.2)) ?_)
      (.of_meas (m_eq measurable_snd.fst (measurable_snd.snd.add measurable_const))))
  · exact (measurable_fst.fst.snd.fst.prodMk measurable_const).prodMk measurable_snd.fst
  · exact (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.snd.prodMk ((hq a).comp measurable_fst))).prodMk measurable_snd.snd

theorem logC_iff {e : Exp} {m : Curve × Curve} (h : Fine e m) (hs : Seen e m) (dir j : Bool) (k : ℤ) (c d : ℝ) :
    LogC e dir j k c d (m, codeOf m, edgeLog e m (baseAngle e m j)) ↔ LogBit e m dir j k c d := by
  unfold LogC LogBit
  refine exists_congr fun q => and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => imp_congr_right fun _ => and_congr_right fun hq => ?_
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := (elog_iff h _ _).1 h1
    have h6 := (vlog_iff h hs j hq _).1 h2
    exact ⟨h4, by rw [← h5, h3, h6]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(_, _), (elog_iff h _ _).2 ⟨h1, rfl⟩, (vlog_iff h hs j hq _).2 rfl, h2⟩

end IGBlueprint.Lib.N78_Dec
