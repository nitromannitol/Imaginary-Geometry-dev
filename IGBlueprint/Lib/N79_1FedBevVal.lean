import IGBlueprint.Lib.N79_1FedUni

/-!
# `BadEvent` of node 79.1: the path of a reference line by closed conditions

`edge`: `stubMap` and `refArg`, extended to the closed strip and to the plane, are continuous. `Val`: the conditions on a path, in these extensions; each is a condition
for points of a dense set. `val_iff`: `Val` is `Rp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedBev

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- The real part, cut to `[0, x]`. -/
def clp (x : ℝ) (w : ℂ) : ℂ := ⟨max 0 (min w.re x), w.im⟩

theorem clp_cont (x : ℝ) : Continuous (clp x) := by
  have : clp x = fun w : ℂ => ((max 0 (min w.re x) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
    funext w; exact Complex.ext (by simp [clp]) (by simp [clp])
  rw [this]
  fun_prop

theorem clp_of {x : ℝ} {w : ℂ} (h : w.re ∈ Icc 0 x) : clp x w = w :=
  Complex.ext (by simp only [clp]; rw [min_eq_left h.2, max_eq_right h.1]) rfl

theorem clp_mem {x : ℝ} (hx : 0 ≤ x) (w : ℂ) : (clp x w).re ∈ Icc 0 x := ⟨le_max_left _ _, max_le hx (min_le_right _ _)⟩

/-- A function on the strip with its values on the edge, on the whole plane. -/
def ext {E : Type} (x : ℝ) (g : ℂ → E) (b : ℝ → E) (w : ℂ) : E := if 0 < (clp x w).re then g (clp x w) else b w.im

theorem ext_pos {E : Type} {x : ℝ} {g : ℂ → E} {b : ℝ → E} {w : ℂ} (h : w.re ∈ Icc 0 x) (h0 : 0 < w.re) : ext x g b w = g w := by
  unfold ext; rw [clp_of h, ite_eq_left h0]

theorem ext_zero {E : Type} {x : ℝ} {g : ℂ → E} {b : ℝ → E} {w : ℂ} (h : w.re ∈ Icc 0 x) (h0 : w.re = 0) : ext x g b w = b w.im := by
  unfold ext; rw [clp_of h, ite_eq_right h0.not_gt]

theorem ext_cont {E : Type} [TopologicalSpace E] {I : AnnularCut} {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) {g : ℂ → E} {b : ℝ → E}
    (hg : ContinuousOn g I.openStrip) (hb : Continuous b)
    (hl : ∀ y : ℝ, Tendsto g (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (b y))) : Continuous (ext x g b) := by
  set f : ℂ → E := fun w => if 0 < w.re then g w else b w.im with hf
  have hS : ContinuousOn f {w : ℂ | w.re ∈ Icc 0 x} := by
    intro w hw
    have hw : w.re ∈ Icc 0 x := hw
    rcases hw.1.eq_or_lt with h0 | h0
    · have h1 : f w = b w.im := ite_eq_right h0.symm.not_gt
      have h2 : ((w.im : ℝ) : ℂ) * Complex.I = w := Complex.ext (by simp [← h0]) (by simp)
      have h3 : {w : ℂ | w.re ∈ Icc 0 x} ⊆ I.openStrip ∪ {w : ℂ | w.re = 0} := fun v hv => by
        have hv : v.re ∈ Icc 0 x := hv
        rcases hv.1.eq_or_lt with h | h
        · exact .inr h.symm
        · exact .inl ⟨h, hv.2.trans_lt hx.2⟩
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h3)
      rw [nhdsWithin_union, h1]
      refine Tendsto.sup ?_ ?_
      · have h4 := hl w.im
        rw [h2] at h4
        exact h4.congr' (eventually_nhdsWithin_of_forall fun v hv => (ite_eq_left (show 0 < v.re from hv.1)).symm)
      · exact ((hb.comp Complex.continuous_im).tendsto w).mono_left nhdsWithin_le_nhds |>.congr'
          (eventually_nhdsWithin_of_forall fun v hv => (ite_eq_right (show ¬ 0 < v.re from (show v.re = 0 from hv).not_gt)).symm)
    · have h1 : I.openStrip ∈ 𝓝 w :=
        (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (show w.re ∈ Ioo 0 I.modulus from ⟨h0, hw.2.trans_lt hx.2⟩)
      refine ContinuousAt.continuousWithinAt ((hg.continuousAt h1).congr ?_)
      filter_upwards [h1] with v hv using (ite_eq_left (show 0 < v.re from hv.1)).symm
  exact hS.comp_continuous (clp_cont x) fun w => clp_mem hx.1.le w

/-- The clock of a path on `[0, τ]`. -/
def tm (τ : ℝ≥0) (v : unitInterval) : ℝ≥0 := (v : ℝ).toNNReal * τ

theorem tm_le (τ : ℝ≥0) (v : unitInterval) : tm τ v ≤ τ := mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 v.2.2)

theorem tm_inj {τ : ℝ≥0} (h : 0 < τ) : Function.Injective (tm τ) := fun v w e => by
  have h3 := congrArg (fun u : ℝ≥0 => (u : ℝ)) (mul_right_cancel₀ h.ne' e)
  simp only [Real.coe_toNNReal _ v.2.1, Real.coe_toNNReal _ w.2.1] at h3
  exact Subtype.ext h3

theorem tm_cont : Continuous fun q : ℝ≥0 × unitInterval => tm q.1 q.2 :=
  (continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_fst

/-- The place of the time `u` in `[0, τ]`. -/
def pls (τ : ℝ≥0) (u : ℝ≥0) : unitInterval := projIcc 0 1 zero_le_one ((u : ℝ) / τ)

theorem pls_cont (τ : ℝ≥0) : Continuous (pls τ) := continuous_projIcc.comp (NNReal.continuous_coe.div_const _)

theorem tm_pls {τ u : ℝ≥0} (h : 0 < τ) (hu : u ≤ τ) : tm τ (pls τ u) = u := by
  have h1 : (u : ℝ) / τ ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one (by exact_mod_cast h)).2 (by exact_mod_cast hu)⟩
  unfold tm pls
  rw [projIcc_of_mem _ h1]
  show ((u : ℝ) / τ).toNNReal * τ = u
  rw [Real.toNNReal_div (by positivity), Real.toNNReal_coe, Real.toNNReal_coe, div_mul_cancel₀ _ h.ne']

theorem pls_tm {τ : ℝ≥0} (h : 0 < τ) (v : unitInterval) : pls τ (tm τ v) = v := tm_inj h (tm_pls h (tm_le τ v))

/-- The conditions on the path, in the extensions. -/
structure Val (I : AnnularCut) (α : ℝ → ℝ) (x : ℝ) (W0 : ℝ) (tp : ℝ≥0 → ℂ) (τ : ℝ≥0) (Y : C(unitInterval, ℂ)) : Prop where
  pos : 0 < τ
  inj : Function.Injective Y
  re : ∀ v, (Y v).re ∈ Icc 0 x
  map : ∀ v, ext x (stubMap I) (fun y => cis (α y)) (Y v) = tp (tm τ v)
  base : (Y 0).re = 0
  start : α (Y 0).im = W0

theorem norm_cis' (a : ℝ) : ‖cis a‖ = 1 := by
  unfold cis; exact Complex.norm_exp_ofReal_mul_I a

/-- Two arguments of one point. -/
theorem arg_two {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) : ∃ k : ℤ, a - b = k * (2 * π) := by
  have h : cis a = cis b := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha.1)) (ha.2.symm.trans hb.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 := congrArg Complex.im hn
  simp at h2
  linarith

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {r : Radial} {α : ℝ → ℝ} {τ : ℝ≥0} {Y : C(unitInterval, ℂ)}

theorem val_iff (hI : I.marked) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus) (hαc : Continuous α)
    (hα : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y))) (hr : Rn p I r) :
    Val I α x (r.W 0) (radialTip r.W) τ Y ↔ ∃ A Pt, Rp I x r A τ Pt ∧ ∀ v, Y v = Pt (tm τ v) := by
  have hA := hr.run.gen
  obtain ⟨-, hlt, -, -, -, -, -, hac, harg⟩ := ref_read I hI ht
  have hW0 : radialCoverTip r.W 0 = (r.W 0 : ℂ) := N23_1.radialCoverTip_zero hA.cont (hA.gen0 0)
  have htip0 : ‖radialTip r.W 0‖ = 1 := by rw [tip_norm hr.exp, hW0]; simp
  constructor
  · intro h
    have hτ := h.pos
    set N : ℂ → ℝ := ext x (refArg I) α with hN
    have hNc : Continuous N := ext_cont hx hac hαc hα
    have hargN : ∀ v, ArgOf (N (Y v)) (radialTip r.W (tm τ v)) := fun v => by
      rw [← h.map v]
      rcases (h.re v).1.eq_or_lt with h0 | h0
      · rw [ext_zero (h.re v) h0.symm, hN, ext_zero (h.re v) h0.symm]
        exact ⟨norm_ne_zero_iff.1 (by rw [norm_cis']; exact one_ne_zero), by rw [norm_cis']; simp⟩
      · rw [ext_pos (h.re v) h0, hN, ext_pos (h.re v) h0]
        exact harg _ ⟨h0, (h.re v).2.trans_lt hx.2⟩
    have hargC : ∀ u, ArgOf (radialCoverTip r.W u).re (radialTip r.W u) := fun u => by
      rw [← hr.exp u]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp]; unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      exact Complex.ext (by simp) (by simp)
    have hNe : ∀ v, N (Y v) = (radialCoverTip r.W (tm τ v)).re := by
      set D : unitInterval → ℝ := fun v => (N (Y v) - (radialCoverTip r.W (tm τ v)).re) / (2 * π) with hD
      have hDc : Continuous D := ((hNc.comp Y.continuous).sub (Complex.continuous_re.comp (hr.cont.comp
        (tm_cont.comp (continuous_const.prodMk continuous_id))))).div_const _
      have hDm : MapsTo D univ (range ((↑) : ℤ → ℝ)) := fun v _ => by
        obtain ⟨k, hk⟩ := arg_two (hargN v) (hargC _)
        exact ⟨k, by rw [hD]; simp only; rw [hk, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
      have : DiscreteTopology (range ((↑) : ℤ → ℝ)) := (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding).discreteTopology
      obtain ⟨y, -, hy⟩ := isPreconnected_univ.eqOn_const_of_mapsTo ⟨this⟩ hDc.continuousOn hDm ⟨_, 0, rfl⟩
      have h0 : D 0 = 0 := by
        rw [hD]; simp only
        rw [hN, ext_zero (h.re 0) h.base, h.start, show tm τ 0 = 0 by simp [tm], hW0]; simp
      intro v
      have h1 : D v = 0 := (hy (mem_univ v)).trans ((hy (mem_univ 0)).symm.trans h0)
      rw [hD] at h1; simp only at h1
      have := (div_eq_zero_iff.1 h1).resolve_right Real.two_pi_pos.ne'
      linarith
    refine ⟨_, fun u => Y (pls τ u), ⟨hτ, (Y.continuous.comp (pls_cont τ)).continuousOn, ?_, fun u _ => h.re _, ?_, ?_, rfl⟩, fun v => ?_⟩
    · intro u hu w hw e
      have := congrArg (tm τ) (h.inj e)
      rwa [tm_pls hτ hu.2, tm_pls hτ hw.2] at this
    · intro u hu h0
      have h1 := h.map (pls τ u)
      have h2 := hNe (pls τ u)
      rw [tm_pls hτ hu] at h1 h2
      rw [ext_pos (h.re _) h0] at h1
      rw [hN, ext_pos (h.re _) h0] at h2
      exact ⟨⟨h0, (h.re _).2.trans_lt hx.2⟩, h1, h2⟩
    · intro u hu h1
      refine lt_of_le_of_ne (h.re _).1 fun h0 => ?_
      have h2 := h.map (pls τ u)
      rw [tm_pls hτ hu, ext_zero (h.re _) h0.symm] at h2
      rw [← h2, norm_cis'] at h1
      exact lt_irrefl _ h1
    · show Y v = Y (pls τ (tm τ v))
      rw [pls_tm hτ]
  · rintro ⟨A, Pt, h, hY⟩
    have hre : ∀ v, (Y v).re ∈ Icc 0 x := fun v => by rw [hY]; exact h.re _ (tm_le τ v)
    have hz : tm τ 0 = 0 := by simp [tm]
    have hb : (Y 0).re = 0 := by
      refine le_antisymm (not_lt.1 fun h0 => ?_) (hre 0).1
      rw [hY, hz] at h0
      obtain ⟨a, b, -⟩ := h.ins 0 zero_le h0
      have := hlt _ a
      rw [b, htip0] at this
      exact lt_irrefl _ this
    refine ⟨h.pos, fun v w e => ?_, hre, fun v => ?_, hb, ?_⟩
    · rw [hY, hY] at e
      exact tm_inj h.pos (h.inj ⟨zero_le, tm_le τ v⟩ ⟨zero_le, tm_le τ w⟩ e)
    · rcases (hre v).1.eq_or_lt with h0 | h0
      · rw [ext_zero (hre v) h0.symm, hY]
        rw [hY] at h0
        have := edge_val hA hr.cont hr.exp hα h (tm_le τ v) h0.symm
        rw [← hr.exp, this]; unfold cis; rw [mul_comm]
      · rw [ext_pos (hre v) h0, hY]
        rw [hY] at h0
        exact (h.ins _ (tm_le τ v) h0).2.1
    · rw [hY, hz] at hb ⊢
      have := edge_val hA hr.cont hr.exp hα h zero_le hb
      rw [hW0] at this
      exact_mod_cast this.symm

end IGBlueprint.Lib.N79_1FedBev
