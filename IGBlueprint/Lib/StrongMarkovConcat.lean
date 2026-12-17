import IGBlueprint.Lib.StrongMarkovStage
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N6_3Ext
import InteractingSLE.Spec.Supplement.GB8Energy
import InteractingSLE.Spec.Supplement.SBLxFinal

/-!
# The restart identity (M2): Loewner concatenation at a time

For a stage `a` with a continuous driver started at `0`, generated, of infinite lifetime, and a
time `t > 0`, the future of the path after the segment up to `t` is the path of the restarted
history, read in the zipping chart at `t`:

  `a.future t = (rpathAt w (fun _ => t) a).map (a.zipChart t)`   (**`future_eq_map`**).

This is the identity `RestartsAs` needs. It reads `zipChart` only on the closed upper half, where
it is fixed. (`liftedFuture` is an epsilon choice among curves with this image, so it can be
replaced by `rpathAt`.)

* Curves: `part_ofRaw`, the part of `ofRaw p` between two clock times is the curve of `p` on the
  matching interval. `after_ofRaw`: the tail of `ofRaw p` after its curve on `[0, σ]` is its curve
  on `[σ, 1]`.
* Drives: the drive `Ψ w` of the restarted history has driver `W (t + ·) − W t` and infinite
  lifetime (`Ψ_cSh`). Its trace is the restarted trace of Leo's `GB8.exists_restart_trace`
  (`ctrace_eq`), so its path is that of a generated stage (`generated_mkStage`).
* Points: the boundary extension of the inverse map at `t` sends the restarted trace to the
  future trace (`GB8.exists_restart_trace`), and the zipping chart is this extension on the
  closed upper half (`N6_3.foldChart_zipChart`).
* `ae_future_eq_map`: the identity holds along every run, almost surely on an infinite lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### Parts of a raw curve -/

/-- A monotone change of clock fixing the ends does not change the curve. -/
theorem ofFun_comp' {F : ℝ → Sph} (hF : ContinuousOn F I) {φ : ℝ → ℝ}
    (hmap : ∀ u ∈ I, φ u ∈ I) (hc : ContinuousOn φ I) (hm : MonotoneOn φ I) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) : Curve.ofFun (F ∘ φ) = Curve.ofFun F := by
  let R : RawCurve := ⟨fun u => F u, hF.comp_continuous continuous_subtype_val Subtype.prop⟩
  let φI : I → I := fun u => ⟨φ u, hmap u u.2⟩
  have hφc : Continuous φI := (hc.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  rw [N1_2.ofFun_eq_ofRaw (q := R) fun u => rfl,
    N1_2.ofFun_eq_ofRaw (q := R.comp ⟨φI, hφc⟩) fun u => rfl]
  exact N6_3.ofRaw_comp_mono hφc (fun u v huv => hm u.2 v.2 huv) (Subtype.ext h0) (Subtype.ext h1)
    fun u => rfl

/-- The normalized clock of `p`, on the reals. -/
def phr (p : RawCurve) (x : ℝ) : ℝ := (Phi p (projIcc 0 1 zero_le_one x) : ℝ)

theorem continuous_phr (p : RawCurve) : Continuous (phr p) :=
  continuous_subtype_val.comp ((Phi_continuous p).comp continuous_projIcc)

theorem monotone_phr (p : RawCurve) : Monotone (phr p) := fun _ _ h =>
  Phi_mono p (monotone_projIcc zero_le_one h)

theorem phr_mem (p : RawCurve) (x : ℝ) : phr p x ∈ I := (Phi p _).2

theorem phr_zero {p : RawCurve} (hL : 0 < Curve.clock p 1) : phr p 0 = 0 := by
  unfold phr
  rw [projIcc_left]
  exact congrArg Subtype.val (Phi_zero p hL)

theorem phr_one {p : RawCurve} (hL : 0 < Curve.clock p 1) : phr p 1 = 1 := by
  unfold phr
  rw [projIcc_right]
  exact congrArg Subtype.val (Phi_one p hL)

theorem run_phr {p : RawCurve} (hL : 0 < Curve.clock p 1) (x : ℝ) :
    (Curve.ofRaw p).run (phr p x) = p (projIcc 0 1 zero_le_one x) := by
  rw [N1_1.run_mk _ (phr_mem p x)]
  exact N1_1.rep_ofRaw_Phi hL _

theorem affine_mem {α β s : ℝ} (hα : α ∈ I) (hβ : β ∈ I) (hab : α ≤ β) (hs : s ∈ I) :
    α + (β - α) * s ∈ I :=
  ⟨by nlinarith [hs.1, hα.1], by nlinarith [hs.2, hβ.2, hs.1]⟩

/-- **The part of `ofRaw p` between two clock times** is the curve of `p` on the matching
interval. -/
theorem part_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) {α β : ℝ} (hα : α ∈ I) (hβ : β ∈ I)
    (hab : α ≤ β) :
    (Curve.ofRaw p).part (phr p α) (phr p β) =
      Curve.ofFun fun s => p (projIcc 0 1 zero_le_one (α + (β - α) * s)) := by
  set c := Curve.ofRaw p
  have hab' : phr p α ≤ phr p β := monotone_phr p hab
  have hlo : ∀ s ∈ I, phr p α ≤ phr p (α + (β - α) * s) := fun s hs =>
    monotone_phr p (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hab) hs.1))
  have hhi : ∀ s ∈ I, phr p (α + (β - α) * s) ≤ phr p β := fun s hs =>
    monotone_phr p (by nlinarith [hs.2, hs.1])
  unfold Curve.part
  rcases hab'.lt_or_eq with hlt | heq
  · set a := phr p α
    set b := phr p β
    have hba : 0 < b - a := sub_pos.2 hlt
    set φ : ℝ → ℝ := fun s => (phr p (α + (β - α) * s) - a) / (b - a) with hφ
    have key : ∀ s, a + (b - a) * φ s = phr p (α + (β - α) * s) := fun s => by
      simp only [hφ]
      field_simp
      ring
    have hφ0 : φ 0 = 0 := by simp [hφ, a]
    have hφ1 : φ 1 = 1 := by
      simp only [hφ, mul_one, add_sub_cancel]
      exact div_self hba.ne'
    have hmono : MonotoneOn φ I := fun x hx y hy hxy =>
      div_le_div_of_nonneg_right (sub_le_sub_right (monotone_phr p (by nlinarith [hx.1, hy.1]))
        _) hba.le
    have hmap : ∀ s ∈ I, φ s ∈ I := fun s hs =>
      ⟨div_nonneg (sub_nonneg.2 (hlo s hs)) hba.le,
        (div_le_one hba).2 (sub_le_sub_right (hhi s hs) _)⟩
    have hcont : ContinuousOn φ I :=
      (((continuous_phr p).comp (continuous_const.add (continuous_const.mul continuous_id))).sub
        continuous_const).div_const _ |>.continuousOn
    have hF : ContinuousOn (fun s => c.run (a + (b - a) * s)) I :=
      ((N17_2Window.continuous_run c).comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    rw [← ofFun_comp' hF hmap hcont hmono hφ0 hφ1]
    refine N6_3.ofFun_congr fun s _ => ?_
    show c.run (a + (b - a) * φ s) = _
    rw [key s, run_phr hL]
  · refine N6_3.ofFun_congr fun s hs => ?_
    have h1 : c.run (phr p α + (phr p β - phr p α) * s) = p (projIcc 0 1 zero_le_one α) := by
      rw [← heq, sub_self, zero_mul, add_zero]
      exact run_phr hL α
    rw [h1]
    refine eq_of_Phi_eq p hL (Subtype.ext ?_)
    have h2 := hhi s hs
    rw [← heq] at h2
    exact le_antisymm (hlo s hs) h2

theorem Lc_ofRaw_pos {p : RawCurve} (hL : 0 < Curve.clock p 1) : 0 < N1_1.Lc (Curve.ofRaw p) := by
  show 0 < Curve.clock (Curve.ofRaw p).rep 1
  rw [N1_1.rep_ofRaw hL, ← Phi_one p hL, clock_q_Phi]
  exact hL

/-- **The tail after an initial piece** of `ofRaw p` is the curve of `p` on the rest. -/
theorem after_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) {σ : ℝ} (hσ : σ ∈ I) :
    (Curve.ofRaw p).after (Curve.ofFun fun s => p (projIcc 0 1 zero_le_one (σ * s))) =
      Curve.ofFun fun s => p (projIcc 0 1 zero_le_one (σ + (1 - σ) * s)) := by
  have h0 := part_ofRaw hL (α := 0) (β := σ) ⟨le_rfl, zero_le_one⟩ hσ hσ.1
  have h1 := part_ofRaw hL (α := σ) (β := 1) hσ ⟨zero_le_one, le_rfl⟩ hσ.2
  rw [phr_zero hL] at h0
  rw [phr_one hL] at h1
  simp only [zero_add, sub_zero] at h0
  rw [← h0, N1_1.after_part _ (phr_mem p σ) (Lc_ofRaw_pos hL), h1]

/-! ### Small facts -/

theorem pt_mem_closure_half' {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h : z ∈ closure IGBlueprint.H := by
    rw [Metric.mem_closure_iff]
    intro e he
    refine ⟨z + ((e / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (z + ((e / 2 : ℝ) : ℂ) * Complex.I).im
      simp
      linarith
    · rw [dist_eq_norm, show z - (z + ((e / 2 : ℝ) : ℂ) * Complex.I) =
          -(((e / 2 : ℝ) : ℂ) * Complex.I) by ring, norm_neg, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)

theorem norm_tendsto_of_pole {f : ℝ≥0 → ℂ} (h : Tendsto (fun t => pt (f t)) atTop (𝓝 pole)) :
    Tendsto (fun t => ‖f t‖) atTop atTop := by
  have h1 : Tendsto f atTop (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  exact tendsto_norm_cocompact_atTop.comp h1

theorem pole_of_norm {f : ℝ≥0 → ℂ} (h : Tendsto (fun t => ‖f t‖) atTop atTop) :
    Tendsto (fun t => pt (f t)) atTop (𝓝 pole) := by
  have h1 : Tendsto f atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 h
  have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [coclosedCompact_eq_cocompact] at h2
  exact h2.comp h1

/-! ### The drive of the restarted history -/

theorem hval_cSh (w : Word) (t : ℝ≥0) {a : Stage} (hl : a.life = ⊤) (s : ℝ≥0) :
    (N2_1.hval (cSh w (fun _ => t) a) s).1 = cW a (t + s) - cW a t := by
  set G : ℝ≥0 → ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) := fun r =>
    (cW a (t + r) - cW a t, fun i => cV .left i.val a (t + r) - cW a t,
      fun j => cV .right j.val a (t + r) - cW a t) with hG
  have hsh : Continuous fun r : ℝ≥0 => t + r := continuous_const.add continuous_id
  have hGc : Continuous G :=
    ((continuous_cW a).comp hsh |>.sub continuous_const).prodMk
      ((continuous_pi fun i => ((continuous_cV _ _ a).comp hsh).sub continuous_const).prodMk
        (continuous_pi fun j => ((continuous_cV _ _ a).comp hsh).sub continuous_const))
  have h : N2_1.hval (cSh w (fun _ => t) a) s = G s := by
    unfold N2_1.hval
    refine Tendsto.limUnder_eq (((hGc.tendsto s).comp
      (InteractingSLE.LawUnique.tendsto_dyadicTime_upperDyadic s)).congr fun n => ?_)
    have hlt : ((InteractingSLE.LawUnique.dyadicTime (InteractingSLE.LawUnique.upperDyadic s n) : ℝ≥0) : ℝ≥0∞) <
        a.life - (t : ℝ≥0∞) := by
      rw [hl, ENNReal.top_sub_coe]
      exact ENNReal.coe_lt_top
    show G _ = (if _ < a.life - (t : ℝ≥0∞) then _ else 0)
    rw [if_pos hlt]
  rw [h]

/-- The drive of the restarted history: driver `W (t + ·) − W t`, infinite lifetime. -/
theorem Ψ_cSh (w : Word) (t : ℝ≥0) {a : Stage} (ha : a ∈ ContStage) (hl : a.life = ⊤) :
    (N2_1.Ψ w (cSh w (fun _ => t) a)).W = InteractingSLE.Sec7.shiftNN a.W t ∧
      (N2_1.Ψ w (cSh w (fun _ => t) a)).life = ⊤ := by
  set x := cSh w (fun _ => t) a
  have hx : x.1 = ⊤ := by
    show a.life - (t : ℝ≥0∞) = ⊤
    rw [hl, ENNReal.top_sub_coe]
  have hcW : cW a = a.W := funext fun r => if_pos ha
  have hf : Continuous (InteractingSLE.Sec7.shiftNN a.W t) :=
    (ha.1.comp (continuous_const.add continuous_id)).sub continuous_const
  have hfz : (fun s => (N2_1.hval x s).1) = InteractingSLE.Sec7.shiftNN a.W t := funext fun s => by
    rw [hval_cSh w t hl s, hcW]
    rfl
  have hfv : StageLaw.frzVal 0 ⊤ (InteractingSLE.Sec7.shiftNN a.W t) =
      InteractingSLE.Sec7.shiftNN a.W t := funext fun s => by
    simp [StageLaw.frzVal]
  refine ⟨funext fun s => ?_, hx⟩
  show (if ((s : ℝ≥0∞)) < x.1 then StageLaw.frzPath 0 x.1 (fun s => (N2_1.hval x s).1) s
    else 0) = _
  rw [hx, if_pos ENNReal.coe_lt_top, hfz, StageLaw.frzPath_eq (hfv.symm ▸ hf), hfv]

theorem ctrace_eq {b : Drive} {v : ℝ≥0 → ℝ} (hv : Continuous v) (hv0 : v 0 = 0)
    {η₂ : ℝ≥0 → ℂ} (hη : InteractingSLE.IsGeneratingTrace v ⊤ η₂) (hW : b.W = v)
    (hl : b.life = ⊤) : StageLaw.ctrace b = η₂ := by
  unfold StageLaw.ctrace
  have hd := InteractingSLE.LP.drivingTrace_eq hη hv.continuousOn hv0 (w' := b.W)
    fun s _ => by rw [hW]
  rw [hl, hd]
  have hc : Continuous η₂ := by
    have h := hη.2.1
    rw [show {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ⊤} = univ from
      eq_univ_of_forall fun x => show (x : ℝ≥0∞) ≤ ⊤ from le_top] at h
    exact continuousOn_univ.1 h
  have e : (fun t : ℝ≥0 => η₂ (min (t : ℝ≥0∞) ⊤).toNNReal) = η₂ := funext fun t => by simp
  rw [e]
  exact StageLaw.creg_eq hc

theorem generated_mkStage {b : Drive} {v : ℝ≥0 → ℝ} (hv : Continuous v) (hv0 : v 0 = 0)
    {η₂ : ℝ≥0 → ℂ} (hη : InteractingSLE.IsGeneratingTrace v ⊤ η₂)
    (htr : Tendsto (fun t => ‖η₂ t‖) atTop atTop) (hW : b.W = v) (hl : b.life = ⊤) :
    (N61_1.mkStage b).generated := by
  have hct := ctrace_eq hv hv0 hη hW hl
  refine ⟨?_, fun t _ => ?_, fun t ht => ?_, fun _ => ?_⟩
  · show InteractingSLE.IsGeneratingTrace b.W b.life (StageLaw.ctrace b)
    rw [hW, hl, hct]
    exact hη
  · show 0 ≤ (StageLaw.ctrace b t).im
    rw [hct]
    exact InteractingSLE.Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hv.continuousOn hv0 t
  · exfalso
    have : b.life ≤ (t : ℝ≥0∞) := ht
    rw [hl] at this
    exact absurd this (not_le.2 ENNReal.coe_lt_top)
  · show Tendsto (pt ∘ StageLaw.ctrace b) atTop (𝓝 pole)
    rw [hct]
    exact pole_of_norm htr

/-! ### The raw path of a stage -/

theorem raw_of_lt {a : Stage} (ha : a ∈ PathMeasurable.good) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    PathMeasurable.raw a (projIcc 0 1 zero_le_one v) = pt (a.η (v / (1 - v)).toNNReal) := by
  rw [PathMeasurable.raw_apply, if_pos ha, projIcc_of_mem _ ⟨hv0, hv1.le⟩]
  show (if v < 1 then _ else _) = _
  rw [if_pos hv1]

theorem raw_one {a : Stage} (ha : a ∈ PathMeasurable.good) (hl : a.life = ⊤) :
    PathMeasurable.raw a (projIcc 0 1 zero_le_one 1) = pole := by
  rw [PathMeasurable.raw_apply, if_pos ha, projIcc_right]
  show (if (1 : ℝ) < 1 then _ else a.endPoint) = _
  rw [if_neg (lt_irrefl _)]
  simp [Stage.endPoint, hl]

theorem clock_raw_pos {a : Stage} (ha : a ∈ PathMeasurable.good) (hl : a.life = ⊤)
    (h0 : a.η 0 = 0) : 0 < Curve.clock (PathMeasurable.raw a) 1 := by
  refine N6_3.clock_pos_of_ne (u := 1) ?_
  have e1 : PathMeasurable.raw a 1 = pole := by
    have := raw_one ha hl
    rwa [projIcc_right] at this
  have e0 : PathMeasurable.raw a 0 = pt 0 := by
    have h := raw_of_lt ha le_rfl zero_lt_one
    have e : PathMeasurable.raw a 0 = PathMeasurable.raw a (projIcc 0 1 zero_le_one 0) := by
      rw [projIcc_left]
      rfl
    rw [e, h]
    simp [h0]
  rw [e1, e0]
  exact OnePoint.infty_ne_coe 0

/-- The clock change of the tail. -/
theorem key_tail (t u : ℝ) (ht : 0 < t) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (t / (1 + t) + 1 / (1 + t) * (u / (1 + t - t * u))) /
      (1 - (t / (1 + t) + 1 / (1 + t) * (u / (1 + t - t * u)))) = t + u / (1 - u) := by
  have h1 : 0 < 1 + t - t * u := by nlinarith
  have h2 : 0 < 1 - u := by linarith
  have h3 : 0 < 1 + t := by linarith
  have e1 : t / (1 + t) + 1 / (1 + t) * (u / (1 + t - t * u)) =
      (t * (1 + t - t * u) + u) / ((1 + t) * (1 + t - t * u)) := by
    field_simp
  have e2 : 1 - (t * (1 + t - t * u) + u) / ((1 + t) * (1 + t - t * u)) =
      (1 - u) / (1 + t - t * u) := by
    rw [one_sub_div (by positivity),
      show (1 + t) * (1 + t - t * u) - (t * (1 + t - t * u) + u) = (1 + t) * (1 - u) by ring,
      mul_div_mul_left _ _ h3.ne']
  have e3 : t + u / (1 - u) = (t * (1 - u) + u) / (1 - u) := by
    rw [eq_div_iff h2.ne', add_mul, div_mul_cancel₀ _ h2.ne']
  rw [e1, e2, e3, div_div_div_eq, div_eq_div_iff (by positivity) h2.ne']
  ring

/-- The future, as an explicit curve. -/
def futFun (a : Stage) (t : ℝ≥0) (u : ℝ) : Sph :=
  if u < 1 then pt (a.η (t + (u / (1 - u)).toNNReal)) else pole

/-- **The future after the segment up to `t`** is the explicit future curve. -/
theorem future_eq {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    a.future t = Curve.ofFun (futFun a t) := by
  have hgood := PathMeasurable.good_of_generated hg
  have h0 : a.η 0 = 0 := hg.1.1
  set P := PathMeasurable.raw a
  have hL := clock_raw_pos hgood hl h0
  have htr : (0 : ℝ) < t := ht
  set σ : ℝ := t / (1 + t) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ < 1 := by rw [hσ, div_lt_one (by positivity)]; linarith
  have h1σ : 1 - σ = 1 / (1 + t) := by rw [hσ]; field_simp; ring
  -- the segment
  have hseg : a.segment t = Curve.ofFun fun s => P (projIcc 0 1 zero_le_one (σ * s)) := by
    set φ : ℝ → ℝ := fun u => (1 + t) * u / (1 + t * u) with hφ
    have hpos : ∀ u ∈ I, 0 < 1 + (t : ℝ) * u := fun u hu => by nlinarith [hu.1]
    have hσφ : ∀ u ∈ I, σ * φ u = t * u / (1 + t * u) := fun u hu => by
      simp only [hσ, hφ]
      have := hpos u hu
      field_simp
    have hσφ1 : ∀ u ∈ I, σ * φ u < 1 := fun u hu => by
      rw [hσφ u hu, div_lt_one (hpos u hu)]
      linarith
    have hmap : ∀ u ∈ I, φ u ∈ I := fun u hu => by
      have := hpos u hu
      refine ⟨by simp only [hφ]; exact div_nonneg (mul_nonneg (by positivity) hu.1) this.le, ?_⟩
      simp only [hφ]
      rw [div_le_one this]
      nlinarith [hu.2]
    have hcont : ContinuousOn φ I := fun u hu =>
      ((continuous_const.mul continuous_id).continuousAt.div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
        (hpos u hu).ne').continuousWithinAt
    have hmono : MonotoneOn φ I := fun x hx y hy hxy => by
      simp only [hφ]
      rw [div_le_div_iff₀ (hpos x hx) (hpos y hy)]
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 1 + t) (sub_nonneg.2 hxy)]
    have hφ0 : φ 0 = 0 := by simp [hφ]
    have hφ1 : φ 1 = 1 := by simp only [hφ, mul_one]; exact div_self (by positivity)
    have hF : ContinuousOn (fun s => P (projIcc 0 1 zero_le_one (σ * s))) I :=
      (P.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))).continuousOn
    rw [← ofFun_comp' hF hmap hcont hmono hφ0 hφ1]
    refine N6_3.ofFun_congr fun u hu => ?_
    show pt (a.η ((t : ℝ) * u).toNNReal) = P (projIcc 0 1 zero_le_one (σ * φ u))
    rw [raw_of_lt hgood (mul_nonneg hσ0 (hmap u hu).1) (hσφ1 u hu), hσφ u hu]
    congr 3
    have := hpos u hu
    field_simp
    ring
  -- the tail
  have hpath : a.path = Curve.ofRaw P := PathMeasurable.path_eq_raw hgood
  show a.path.after (a.segment t) = _
  rw [hseg, hpath, after_ofRaw hL ⟨hσ0, hσ1.le⟩]
  set φ : ℝ → ℝ := fun u => u / (1 + t - t * u) with hφ
  have hpos : ∀ u ∈ I, 0 < 1 + (t : ℝ) - t * u := fun u hu => by nlinarith [hu.2]
  have hmap : ∀ u ∈ I, φ u ∈ I := fun u hu => by
    have := hpos u hu
    refine ⟨by simp only [hφ]; exact div_nonneg hu.1 this.le, ?_⟩
    simp only [hφ]
    rw [div_le_one this]
    nlinarith [hu.2]
  have hcont : ContinuousOn φ I := fun u hu =>
    (continuous_id.continuousAt.div
      ((continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
      (hpos u hu).ne').continuousWithinAt
  have hmono : MonotoneOn φ I := fun x hx y hy hxy => by
    simp only [hφ]
    rw [div_le_div_iff₀ (hpos x hx) (hpos y hy)]
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 1 + t) (sub_nonneg.2 hxy)]
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφ1 : φ 1 = 1 := by simp only [hφ, mul_one, add_sub_cancel_right]; exact div_one 1
  have hF : ContinuousOn (fun s => P (projIcc 0 1 zero_le_one (σ + (1 - σ) * s))) I :=
    (P.continuous.comp (continuous_projIcc.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  rw [← ofFun_comp' hF hmap hcont hmono hφ0 hφ1]
  refine N6_3.ofFun_congr fun u hu => ?_
  show P (projIcc 0 1 zero_le_one (σ + (1 - σ) * φ u)) = futFun a t u
  unfold futFun
  rcases hu.2.lt_or_eq with hu1 | hu1
  · rw [if_pos hu1]
    have hp := hpos u hu
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    have hv1 : σ + (1 - σ) * φ u < 1 := by
      rw [h1σ]
      simp only [hσ, hφ]
      rw [← sub_pos]
      field_simp
      nlinarith
    have hv0 : 0 ≤ σ + (1 - σ) * φ u := add_nonneg hσ0 (mul_nonneg (by linarith) (hmap u hu).1)
    rw [raw_of_lt hgood hv0 hv1]
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ (div_nonneg hv0 (by linarith)),
      Real.coe_toNNReal _ (div_nonneg hu.1 h1u.le)]
    rw [h1σ]
    simp only [hσ, hφ]
    exact key_tail t u htr hu.1 hu1
  · rw [hu1, if_neg (lt_irrefl _), hφ1, mul_one, add_sub_cancel]
    exact raw_one hgood hl

/-! ### The restart identity -/

/-- **The restart identity (M2).** -/
theorem future_eq_map (w : Word) {a : Stage} (ha : a ∈ ContStage) (hw0 : a.W 0 = 0)
    (hg : a.generated) (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    a.future t = (rpathAt w (fun _ => t) a).map (a.zipChart t) := by
  have hW : Continuous a.W := ha.1
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hend : Tendsto (fun s => pt (a.η s)) atTop (𝓝 pole) := by
    have h := PathMeasurable.tendsto_end hg
    simpa [Stage.endPoint, hl] using h
  obtain ⟨η₂, hη₂, htr₂, heq, h0⟩ :=
    InteractingSLE.Supp8.GB8.exists_restart_trace hW hw0 hγ (norm_tendsto_of_pole hend) t
  set b := N2_1.Ψ w (cSh w (fun _ => t) a)
  obtain ⟨hbW, hbl⟩ := Ψ_cSh w t ha hl
  have hv : Continuous (InteractingSLE.Sec7.shiftNN a.W t) :=
    (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hv0 := InteractingSLE.Sec7.shiftNN_zero a.W t
  have hct := ctrace_eq hv hv0 hη₂ hbW hbl
  have hSg := generated_mkStage hv hv0 hη₂ htr₂ hbW hbl
  have hSgood := PathMeasurable.good_of_generated hSg
  set S := N61_1.mkStage b
  have hSl : S.life = ⊤ := hbl
  have hSη : S.η = η₂ := hct
  set P₂ := PathMeasurable.raw S
  have hL₂ := clock_raw_pos hSgood hSl (by rw [hSη]; exact hη₂.1)
  -- the charts
  have hZspec := Classical.epsilon_spec (N6_3.ext_unzip hW hw0 hg hl ht)
  set Z := a.zipChart t
  have hZ : ContinuousOn Z (closure half) := hZspec.1
  have hV : Continuous (N6_3.foldChart Z) := N6_3.continuous_foldChart hZ
  have hfold := N6_3.foldChart_zipChart hW hw0 hg hl ht
  -- the values of the restarted path lie in the closed upper half
  have hP₂ : ∀ u, P₂ u ∈ closure half := fun u => by
    rw [PathMeasurable.raw_apply, if_pos hSgood]
    show (if (u : ℝ) < 1 then _ else S.endPoint) ∈ closure half
    split_ifs
    · rw [hSη]
      exact pt_mem_closure_half'
        (InteractingSLE.Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη₂ hv.continuousOn hv0 _)
    · simp only [Stage.endPoint, hSl, if_true]
      exact N1_1.pole_mem_closure_half
  -- the map side
  have hmap : (rpathAt w (fun _ => t) a).map Z =
      Curve.ofRaw ((ContinuousMap.mk _ hV).comp P₂) := by
    have e1 : rpathAt w (fun _ => t) a = Curve.ofRaw P₂ := rfl
    rw [e1]
    have e2 : (Curve.ofRaw P₂).map Z = (Curve.ofRaw P₂).map (N6_3.foldChart Z) := by
      refine N6_3.ofFun_congr fun u hu => ?_
      show Z ((Curve.ofRaw P₂).run u) = N6_3.foldChart Z ((Curve.ofRaw P₂).run u)
      rw [N1_1.run_mk _ hu, N1_1.rep_ofRaw hL₂]
      exact (N6_3.foldChart_of_mem Z (hP₂ _)).symm
    rw [e2, N61_1.map_eq_ofRaw hV]
    symm
    refine N6_3.ofRaw_comp_mono (Phi_continuous P₂) (Phi_mono P₂) (Phi_zero P₂ hL₂)
      (Phi_one P₂ hL₂) fun u => ?_
    show N6_3.foldChart Z (P₂ u) = N6_3.foldChart Z ((Curve.ofRaw P₂).rep (Phi P₂ u))
    rw [N1_1.rep_ofRaw_Phi hL₂]
  rw [hmap, future_eq hg hl ht]
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  show N6_3.foldChart Z (P₂ u) = futFun a t u
  rw [hfold]
  rw [PathMeasurable.raw_apply, if_pos hSgood]
  show N6_3Inv.uzChart a.toDrive.realDriver t (if (u : ℝ) < 1 then _ else S.endPoint) = _
  unfold futFun
  split_ifs with hu
  · rw [hSη]
    set r := ((u : ℝ) / (1 - u)).toNNReal
    have him := InteractingSLE.Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη₂ hv.continuousOn hv0 r
    have hfo : N6_3Inv.foldI (η₂ r) = η₂ r := Complex.ext rfl (by simp [N6_3Inv.foldI, abs_of_nonneg him])
    show pt (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv a.toDrive.realDriver t)
      (N6_3Inv.foldI (η₂ r))) = _
    rw [hfo]
    by_cases hr : r = 0
    · rw [hr, hη₂.1, add_zero]
      exact congrArg pt h0
    · rw [heq r (pos_iff_ne_zero.2 hr)]
      rfl
  · simp only [Stage.endPoint, hSl, if_true]
    rfl

/-- **The restart identity along a run**, almost surely on an infinite lifetime. -/
theorem ae_future_eq_map {K : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs K w e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ → ∀ t : ℝ≥0, 0 < t →
      (X ω).future t = (rpathAt w (fun _ => t) (X ω)).map ((X ω).zipChart t) := by
  obtain ⟨-, ⟨F, Bm, hEv⟩, hfrz⟩ := hR
  filter_upwards [hfrz, hEv.2.2.2.2.2] with ω hf hp hl t ht
  exact future_eq_map w ⟨hf.1.1, hf.1.2.1⟩ hp.1 hf.2 hl ht

end IGBlueprint.Lib.StrongMarkov
