import IGBlueprint.Lib.N61_1ForceRead

/-! A rational cut just before a strict record. The landing and the
final segment miss the old marks and the entire previous real record. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N61_1
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

open QuantumZipper.RS (shiftDrive)

variable {a : Stage} {s : Side} {x y : ℝ} {w : Word} {T t : ℝ≥0}

theorem late_rational_cut (hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η)
    (hT : a.η T = (x : ℂ)) (hx : 0 < s.sign * x) (hy : y < s.sign * x)
    (hm : x ∉ w.marks) :
    ∃ q : ℚ, 0 < (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal < T ∧
      ∀ v ∈ Icc (q : ℝ).toNNReal T,
        max y 0 < s.sign * (a.η v).re ∧ (a.η v).re ∉ w.marks := by
  have hpos : 0 < T := by
    refine lt_of_le_of_ne bot_le fun he => ?_
    have he' : T = 0 := he.symm
    rw [he',hγ.1] at hT
    have hz : x = 0 := by exact_mod_cast hT.symm
    simp [hz] at hx
  have hfin : w.marks.Finite :=
    ((markSet w).finite_toSet).subset (fun _ h => mem_markSet.mpr h)
  have hcont : Continuous a.η := continuousOn_univ.mp
    (hγ.2.1.mono fun u _ => show (u : ℝ≥0∞) ≤ ⊤ from le_top)
  have hc := Complex.continuous_re.comp hcont
  have hh : ∀ᶠ v in 𝓝 T, max y 0 < s.sign * (a.η v).re ∧ (a.η v).re ∉ w.marks := by
    have h' : (a.η T).re = x := by rw [hT,Complex.ofReal_re]
    exact (((continuous_const.mul hc).tendsto T).eventually
      (lt_mem_nhds (by simp only [Pi.mul_apply,Function.comp_apply,h']; exact max_lt hy hx))).and
      ((hc.tendsto T).eventually (hfin.isClosed.isOpen_compl.mem_nhds (by simp only [Function.comp_apply,h']; exact hm)))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨q,hq,hqT⟩ := exists_rat_btwn (show max ((T : ℝ) - δ) 0 < T from
    max_lt (sub_lt_self _ hδ) (NNReal.coe_pos.mpr hpos))
  have hq0 := (le_max_right _ _).trans_lt hq
  refine ⟨q,Real.toNNReal_pos.mpr hq0,NNReal.coe_lt_coe.mp (by
    rw [Real.coe_toNNReal _ hq0.le]; exact hqT),?_⟩
  intro v hv
  have h1 := NNReal.coe_le_coe.mpr hv.1
  rw [Real.coe_toNNReal _ hq0.le] at h1
  apply hd
  rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hv.2))]
  linarith [(le_max_left _ _).trans_lt hq]

theorem alive_beyond_record (hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η)
    (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hprev : ∀ u < T, ∀ z : ℝ, a.η u = z → s.sign * z ≤ y)
    (ht : t < T) {r : ℝ} (hr : max y 0 < s.sign * r) :
    r ∈ alive a.toDrive.realDriver t := by
  have hy := (le_max_left _ _).trans_lt hr
  have hp := (le_max_right _ _).trans_lt hr
  by_contra hn
  cases s with
  | right =>
    simp only [Side.sign,one_mul] at hy hp hprev
    obtain ⟨u,hu,z,hz,he⟩ :=
      InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy hγ hW hw0 hp hn
    exact (not_le.mpr hy) (hz.trans (hprev u (hu.trans_lt ht) z he))
  | left =>
    simp only [Side.sign,neg_one_mul] at hy hp hprev
    have hs : InteractingSLE.ZhanGT4.IsSwallowedBy (fun u : ℝ => (-a.W) u.toNNReal) (-r) t :=
      fun ⟨u,hu⟩ => hn ((InteractingSLE.exists_isForwardSol_neg_iff
        (W := a.toDrive.realDriver)).mp ⟨u,hu⟩)
    obtain ⟨u,hu,z,hz,he⟩ :=
      InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy
        (InteractingSLE.LP.isGeneratingTrace_reflect hγ) hW.neg (by simp [hw0]) hp hs
    have he' : a.η u = ((-z : ℝ) : ℂ) := by
      have hh := congrArg InteractingSLE.LP.reflectC he
      rw [InteractingSLE.LP.reflectC_reflectC] at hh
      rw [hh]
      simp [InteractingSLE.LP.reflectC]
    linarith [hprev u (hu.trans_lt ht) (-z) he']

theorem shifted_misses_marks (hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η)
    (hW : Continuous a.W) (hw0 : a.W 0 = 0) (hl : a.life = ⊤)
    (htr : a.toDrive.transports w)
    (hprev : ∀ u < T, ∀ z : ℝ, a.η u = z → s.sign * z ≤ y)
    (ht : t < T)
    (haway : ∀ v ∈ Icc t T, max y 0 < s.sign * (a.η v).re ∧ (a.η v).re ∉ w.marks)
    {m : ℝ} (hm : m ∈ (a.reword w t).marks) (hne : m ≠ 0)
    (u : ℝ≥0) (hu : u ≤ T - t) :
    InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) u ≠ (m : ℂ) := by
  intro htip
  have hη : InteractingSLE.IsLoewnerTrace a.toDrive.realDriver (fun v : ℝ => a.η v.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  obtain ⟨r,hr,hmark⟩ := mark_impression (by rw [hl]; exact ENNReal.coe_lt_top)
    hW hw0 hη htr hm hne
  have hcw : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hw : a.toDrive.realDriver 0 = 0 := by
    change a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero,hw0]
  have hi := (hη.extendFrom_shift_tip hcw hw t.coe_nonneg u.coe_nonneg).2.1
  rw [htip,hr,← NNReal.coe_add,Real.toNNReal_coe] at hi
  have hav := haway (t + u) ⟨le_add_of_nonneg_right bot_le, (add_le_add le_rfl hu).trans_eq
    (add_tsub_cancel_of_le ht.le)⟩
  rw [← hi,Complex.ofReal_re] at hav
  exact hav.2 (hmark (alive_beyond_record hγ hW hw0 hprev ht hav.1))

end IGBlueprint.Lib.N61_1
