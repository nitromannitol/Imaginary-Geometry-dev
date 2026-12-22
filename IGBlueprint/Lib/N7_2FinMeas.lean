import IGBlueprint.Lib.N7_2FinExpo

/-!
# Node 7.2: side derivatives and ratios are almost everywhere measurable

On an avoided shore the side derivative at a mark and the ratio of two marks are limits of
functionals of the state path, so they are almost everywhere measurable for the law of the curve.
Almost sure properties of the path of a stage pass to the law of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5W

variable {k : ℝ} {u : Word}

/-- **The curve law from the law of the state path.** -/
theorem on_curves (hko : ordinary k) (hu : u.legal) {P : Stage → Prop}
    (h : ∀ᵐ a ∂stageLaw k u, P a) :
    ∃ μ : Measure (PS (Fin u.left.length ⊕ Fin u.right.length)), IsProbabilityMeasure μ ∧
      chordal k u = μ.map crv ∧ ∀ᵐ f ∂μ, (stgOf f).path = crv f ∧
        toPS u.left.length u.right.length (stgOf f).toDrive = f ∧ P (stgOf f) := by
  have hk := hko.1
  have hP := StageLaw.isProbabilityMeasure_stageLaw hk hu.1
  have hae := ae_facts hko (N5_2.ready_of_legal hu)
  have hm : Measurable fun a : Stage => toPS u.left.length u.right.length a.toDrive :=
    (measurable_toPS _ _).comp measurable_toDrive
  set μ := stLaw k u.left.length u.right.length u with hμ
  have hstg : μ.map stgOf = stageLaw k u := by
    rw [hμ, stLaw, Measure.map_map measurable_stgOf hm]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hae] with a ⟨hf, hg, _, hp, _, hl⟩
    exact stgOf_toPS hf hg hp (hl hu)
  have hcrv : ∀ᵐ f ∂μ, (stgOf f).path = crv f ∧
        toPS u.left.length u.right.length (stgOf f).toDrive = f ∧ P (stgOf f) := by
    have h := hae.and h
    rw [← hstg] at h
    filter_upwards [ae_of_ae_map measurable_stgOf.aemeasurable h] with f
      ⟨⟨hf, hg, _, hp, _, hl⟩, h1⟩
    have e : toPS u.left.length u.right.length (stgOf f).toDrive = f := toPS_drvOf f
    have hc := crv_toPS (nL := u.left.length) (nR := u.right.length) hg ⟨hf.1, hf.2.1⟩ hp (hl hu)
    rw [e] at hc
    exact ⟨hc.symm, e, h1⟩
  refine ⟨μ, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, hcrv⟩
  show (stageLaw k u).map Stage.path = _
  rw [← hstg, AEMeasurable.map_map_of_aemeasurable (by
    rw [hstg]; exact PathMeasurable.aemeasurable_path hk hu.1) measurable_stgOf.aemeasurable]
  exact Measure.map_congr (hcrv.mono fun f h => h.1)

theorem ae_curve (hko : ordinary k) (hu : u.legal) {p : Curve → Prop}
    (h : ∀ᵐ a ∂stageLaw k u, p a.path) : ∀ᵐ c ∂chordal k u, p c := by
  obtain ⟨μ, hμ, he, h1⟩ := on_curves hko hu h
  rw [he]
  refine AeFactor.ae_map_of_ae measurable_crv (h1.mono fun f hf => ?_)
  rw [← hf.1]; exact hf.2.2

theorem aem_curve (hko : ordinary k) (hu : u.legal)
    {φ : ℕ → PS (Fin u.left.length ⊕ Fin u.right.length) → ℝ} (hφ : ∀ n, Measurable (φ n))
    {ψ : Curve → ℝ} (h : ∀ᵐ a ∂stageLaw k u,
      Tendsto (fun n => φ n (toPS _ _ a.toDrive)) atTop (𝓝 (ψ a.path))) :
    AEMeasurable ψ (chordal k u) := by
  obtain ⟨μ, hμ, he, h1⟩ := on_curves hko hu h
  rw [he]
  refine AeFactor.aemeasurable_of_factor measurable_crv (Measurable.liminf hφ)
    (h1.mono fun f ⟨hf, hf', hf2⟩ => ?_)
  rw [hf', hf] at hf2
  exact hf2.liminf_eq

/-- **Almost every curve avoiding the shore has a full shore pocket.** -/
theorem ae_nrm (hko : ordinary k) (hu : u.legal) :
    ∀ᵐ c ∂chordal k u, ∀ s : Side, Disjoint c.trace s.physicalRay → Nrm c s := by
  refine ae_curve hko hu ?_
  filter_upwards [ae_facts hko (N5_2.ready_of_legal hu)] with a ⟨hf, hg, hsim, h0, _, hl⟩ s hd
  exact (Shore.mk hf.1 hg hsim h0 (hl hu) hd).nrm

theorem ae_shore (hko : ordinary k) (hu : u.legal) {s : Side}
    (h : ∀ᵐ c ∂chordal k u, Disjoint c.trace s.physicalRay) :
    ∀ᵐ a ∂stageLaw k u, Shore a s ∧ a.toDrive.transports u ∧
      (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) := by
  have h' := ae_of_ae_map (PathMeasurable.aemeasurable_path hko.1 hu.1) h
  filter_upwards [ae_facts hko (N5_2.ready_of_legal hu), h'] with a ⟨hf, hg, hsim, h0, ht, hl⟩ hd
  exact ⟨⟨hf.1, hg, hsim, h0, hl hu, hd⟩, ht, hf.1, hf.2.1⟩

/-! ### Limits on a shore -/

section Limits

variable {a : Stage} {s : Side}

theorem Mk.gap_lim (h : Shore a s) {x : ℝ} {H K : ℝ≥0 → ℝ} (h0 : Mk a s 0 K) (hx : Mk a s x H) :
    Tendsto (fun t : ℝ≥0 => lamF a (pk a.path s) t * (H t - K t)) atTop (𝓝 (gS a.path s x)) := by
  have := (hx.lim' h).sub (h0.lim' h)
  rw [h.inv_zero, sub_zero] at this
  exact this.congr fun t => by ring

theorem Mk.ratio_lim (h : Shore a s) {x y : ℝ} {H K J : ℝ≥0 → ℝ} (h0 : Mk a s 0 K)
    (hx : Mk a s x H) (hy : Mk a s y J) (hy' : y ∈ s.ray) :
    Tendsto (fun t : ℝ≥0 => (H t - K t) / (J t - K t)) atTop
      (𝓝 (gS a.path s x / gS a.path s y)) := by
  have := (h0.gap_lim h hx).div (h0.gap_lim h hy) (ray_ne (h.inv hy').1)
  refine this.congr' (h.lam.mono fun t ht => ?_)
  exact mul_div_mul_left _ _ ht.ne'

theorem Mk.der_lim (h : Shore a s) {x : ℝ} {H K : ℝ≥0 → ℝ} (h0 : Mk a s 0 K) (hx : Mk a s x H)
    (hx' : x ∈ s.ray) :
    Tendsto (fun t : ℝ≥0 => Real.exp (-∫ r in (0 : ℝ)..t, 2 / H r.toNNReal ^ 2) / (H t - K t)) atTop
      (𝓝 (deriv (gS a.path s) x / gS a.path s x)) := by
  have := (h.deriv_lim hx').2.div (h0.gap_lim h hx) (ray_ne (h.inv hx').1)
  refine this.congr' (h.lam.mono fun t ht => ?_)
  have e : dFl a t x = Real.exp (-∫ r in (0 : ℝ)..t, 2 / H r.toNNReal ^ 2) := by
    unfold dFl
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [hx.eq hx' r.toNNReal, Real.coe_toNNReal _ hr.1]
  show lamF a (pk a.path s) t * dFl a t x / (lamF a (pk a.path s) t * (H t - K t)) = _
  rw [e]
  exact mul_div_mul_left _ _ ht.ne'

end Limits

/-! ### Measurability -/

/-- The accumulated rate of a mark is measurable. -/
theorem measurable_rateInt {ι : Type} [Fintype ι] (n : ℕ) (i : ι) :
    Measurable fun f : PS ι => ∫ r in (0 : ℝ)..(PS.hz n : ℝ≥0),
      2 / (f.V i r.toNNReal - f.W r.toNNReal) ^ 2 := by
  have hj := PS.measurable_joint (ι := ι) n
  refine Measurable.mono (ma := PS.filt ι n) ?_ ((PS.filt ι).le n) le_rfl
  let _ : MeasurableSpace (PS ι) := PS.filt ι n
  have e : (fun f : PS ι => ∫ r in (0 : ℝ)..(PS.hz n : ℝ≥0),
      2 / (f.V i r.toNNReal - f.W r.toNNReal) ^ 2) = fun f => ∫ r in Ioc (0 : ℝ) (PS.hz n : ℝ≥0),
      2 / ((f.1 (min r.toNNReal (PS.hz n))).2 i - (f.1 (min r.toNNReal (PS.hz n))).1) ^ 2 :=
    funext fun f => by
      rw [intervalIntegral.integral_of_le (PS.hz n).coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have : r.toNNReal ≤ PS.hz n := Real.toNNReal_le_iff_le_coe.2 hr.2
      simp only [min_eq_left this]
      rfl
  rw [e]
  have hg : Measurable fun s : ℝ × (ι → ℝ) => 2 / (s.2 i - s.1) ^ 2 :=
    have h1 : Measurable fun s : ℝ × (ι → ℝ) => s.2 i := (measurable_pi_apply i).comp measurable_snd
    have h2 : Measurable fun s : ℝ × (ι → ℝ) => s.2 i - s.1 := h1.sub measurable_fst
    measurable_const.div (h2.pow_const 2)
  exact ((hg.comp hj).stronglyMeasurable.integral_prod_left').measurable

theorem measurable_mark {ι : Type} [Fintype ι] (n : ℕ) (i : ι) :
    Measurable fun f : PS ι => f.V i (PS.hz n) - f.W (PS.hz n) := by
  have hev : Measurable fun f : PS ι => f.1 (PS.hz n) :=
    (measurable_pi_apply _).comp measurable_subtype_coe
  exact ((measurable_pi_apply i).comp (measurable_snd.comp hev)).sub (measurable_fst.comp hev)

/-- A mark of the state path of a stage, seen from the driver. -/
def mkr (u : Word) (a : Stage) (i : Fin u.left.length ⊕ Fin u.right.length) (t : ℝ≥0) : ℝ :=
  (toPS u.left.length u.right.length a.toDrive).V i t -
    (toPS u.left.length u.right.length a.toDrive).W t

theorem ae_mk (S : Shp) {σ : Vals S} (hko : ordinary k) (hu : (S.word σ).legal) (s : Side)
    (h : ∀ᵐ c ∂chordal k (S.word σ), Disjoint c.trace s.physicalRay) :
    ∃ ix : Fin (S.n s + 1) → Fin (S.word σ).left.length ⊕ Fin (S.word σ).right.length,
      ∀ᵐ a ∂stageLaw k (S.word σ), Shore a s ∧
        ∀ j, Mk a s (S.posn s j) (mkr (S.word σ) a (ix j)) := by
  cases s
  · refine ⟨fun j => .inl (finCongr (S.length_side σ .left) j), ?_⟩
    filter_upwards [ae_shore hko hu h] with a ⟨hs, ht, hc⟩
    refine ⟨hs, fun j => ?_⟩
    have := mk_left hs ht (finCongr (S.length_side σ .left) j)
    rw [S.xL_eq] at this
    have e : mkr (S.word σ) a (.inl (finCongr (S.length_side σ .left) j)) =
        fun t => a.toDrive.left (S.word σ) (finCongr (S.length_side σ .left) j) t - a.W t :=
      funext fun t => by simp only [mkr, PS.V, PS.W, toPS_eq hc]; rfl
    rw [e]; exact this
  · refine ⟨fun j => .inr (finCongr (S.length_side σ .right) j), ?_⟩
    filter_upwards [ae_shore hko hu h] with a ⟨hs, ht, hc⟩
    refine ⟨hs, fun j => ?_⟩
    have := mk_right hs ht (finCongr (S.length_side σ .right) j)
    rw [S.xR_eq] at this
    have e : mkr (S.word σ) a (.inr (finCongr (S.length_side σ .right) j)) =
        fun t => a.toDrive.right (S.word σ) (finCongr (S.length_side σ .right) j) t - a.W t :=
      funext fun t => by simp only [mkr, PS.V, PS.W, toPS_eq hc]; rfl
    rw [e]; exact this

theorem tend_hz : Tendsto PS.hz atTop atTop := tendsto_hz

/-- **The side derivative at a mark is almost everywhere measurable.** -/
theorem aem_d (S : Shp) {σ : Vals S} (hko : ordinary k) (hu : (S.word σ).legal) {s : Side}
    (h : ∀ᵐ c ∂chordal k (S.word σ), Disjoint c.trace s.physicalRay) (i : Fin (S.n s)) :
    AEMeasurable (fun c => sideD c (S.x s i)) (chordal k (S.word σ)) := by
  obtain ⟨ix, hix⟩ := ae_mk S hko hu s h
  refine aem_curve hko hu (φ := fun n f => |S.x s i| * |Real.exp (-∫ r in (0 : ℝ)..(PS.hz n : ℝ≥0),
      2 / (f.V (ix i.succ) r.toNNReal - f.W r.toNNReal) ^ 2) /
      ((f.V (ix i.succ) (PS.hz n) - f.W (PS.hz n)) - (f.V (ix 0) (PS.hz n) - f.W (PS.hz n)))|)
    (fun n => (((Real.measurable_exp.comp (measurable_rateInt n _).neg).div
      ((measurable_mark n _).sub (measurable_mark n _))).abs.const_mul _)) ?_
  filter_upwards [hix] with a ⟨hs, hm⟩
  have h0 := hm 0
  have h1 := hm i.succ
  have e0 : S.posn s 0 = 0 := by simp [Shp.posn]
  have e1 : S.posn s i.succ = S.x s i := by simp [Shp.posn]
  rw [e0] at h0; rw [e1] at h1
  have hl := ((h0.der_lim hs h1 (S.mem s i)).comp tend_hz).abs.const_mul |S.x s i|
  have hn := hs.nrm
  rw [hn.dEq (S.mem s i)]
  rw [abs_div, abs_of_pos (hn.der (S.mem s i)), ← mul_div_assoc] at hl
  exact hl

/-- **The ratio of two marks is almost everywhere measurable.** -/
theorem aem_ratio (S : Shp) {σ : Vals S} (hko : ordinary k) (hu : (S.word σ).legal) {s : Side}
    (h : ∀ᵐ c ∂chordal k (S.word σ), Disjoint c.trace s.physicalRay) (i j : Fin (S.n s)) :
    AEMeasurable (fun c => sideRatio c (S.x s i) (S.x s j)) (chordal k (S.word σ)) := by
  obtain ⟨ix, hix⟩ := ae_mk S hko hu s h
  refine aem_curve hko hu (φ := fun n f =>
      |((f.V (ix i.succ) (PS.hz n) - f.W (PS.hz n)) - (f.V (ix 0) (PS.hz n) - f.W (PS.hz n))) /
      ((f.V (ix j.succ) (PS.hz n) - f.W (PS.hz n)) - (f.V (ix 0) (PS.hz n) - f.W (PS.hz n)))|)
    (fun n => (((measurable_mark n _).sub (measurable_mark n _)).div
      ((measurable_mark n _).sub (measurable_mark n _))).abs) ?_
  filter_upwards [hix] with a ⟨hs, hm⟩
  have h0 := hm 0
  have h1 := hm i.succ
  have h2 := hm j.succ
  have e0 : S.posn s 0 = 0 := by simp [Shp.posn]
  have e1 : ∀ i, S.posn s i.succ = S.x s i := fun i => by simp [Shp.posn]
  rw [e0] at h0; rw [e1] at h1 h2
  have hl := ((h0.ratio_lim hs h1 h2 (S.mem s j)).comp tend_hz).abs
  rw [hs.nrm.rEq (S.mem s i) (S.mem s j)]
  rw [abs_div] at hl
  exact hl

end IGBlueprint.Lib.N7_2Fin
