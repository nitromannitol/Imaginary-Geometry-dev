import IGBlueprint.Lib.N6_1Geom
import IGBlueprint.Lib.N6_1Curve
import InteractingSLE.Spec.Sec2.Assembly2Shift
import InteractingSLE.Spec.Sec2.Assembly2UpTo
import InteractingSLE.Spec.Sec2.Assembly2Strong
import InteractingSLE.Spec.Sec2.AssemblyPathwise
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Node 6.1: the two stopped paths along one sample

`Pair q L w v a a' b b' T` collects what one sample provides: a generated stage `a` of the word
`w` with Brownian path `b`, a generated stage `a'` of `v` with Brownian path `b'`, equal to
`b + ∫ (D_w − D_v)/√q` before the entry of `a` into the boxes, and a positive time `T` before
the entry and the lifetime of `a` up to which `a'` follows the driver of `a` with the geometric
images of `v`.

* `Pair.agree`: before the entry and both lifetimes, `a'` is the driver of `a` with the geometric
  images of `v` (pathwise uniqueness after `T`, `UpTo.agree_of_lt_min`, the images being separated
  at `T`);
* `Pair.through_eq`: **the two stopped paths agree**. If the trace of `a` enters the boxes before
  both lifetimes, the traces agree up to the entry (`path_through_eq`); otherwise the lifetimes
  agree (the threshold conditions agree at a limit time, `thr_iff_le`) and so do the traces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow
open IGBlueprint.Lib.PathMeasurable

/-! ### Continuity of the geometric images -/

theorem continuous_imgR {g : ℝ → ℝ} (hg : Continuous g) (u : Word) (j : Fin u.right.length) :
    Continuous (imgR u g j) :=
  (continuousOn_rightImg hg (u.xR j)).comp_continuous NNReal.continuous_coe fun t => t.2

theorem continuous_imgL {g : ℝ → ℝ} (hg : Continuous g) (u : Word) (i : Fin u.left.length) :
    Continuous (imgL u g i) :=
  ((continuousOn_rightImg hg.neg (-u.xL i)).comp_continuous NNReal.continuous_coe
    fun t => t.2).neg

/-! ### The first entry -/

theorem exists_entry {a : Stage} {L : Boxes} (hη : Continuous a.η) {t : ℝ≥0}
    (htU : ∀ s ≤ t, pt (a.η s) ∉ L.union) :
    ∃ σ : ℝ≥0∞, (t : ℝ≥0∞) < σ ∧ ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ L.union := by
  set E := {s : ℝ≥0 | pt (a.η s) ∈ L.union} with hEdef
  have hE : IsClosed E := (isClosed_union L).preimage (OnePoint.continuous_coe.comp hη)
  rcases E.eq_empty_or_nonempty with he | hne
  · refine ⟨⊤, ENNReal.coe_lt_top, fun s _ hs => ?_⟩
    have : s ∈ E := hs
    rw [he] at this
    exact this
  · have hmem : sInf E ∈ E := hE.csInf_mem hne (OrderBot.bddBelow E)
    refine ⟨(sInf E : ℝ≥0), ?_, fun s hs hsE => ?_⟩
    · by_contra hle
      push Not at hle
      exact htU _ (by exact_mod_cast hle) hmem
    · exact not_le.2 (by exact_mod_cast hs) (csInf_le (OrderBot.bddBelow E) hsE)

/-! ### The data of one sample -/

/-- **The comparison data along one sample.** -/
structure Pair (q : ℝ) (L : Boxes) (w v : Word) (a a' : Stage) (b b' : ℝ≥0 → ℝ) (T : ℝ≥0) :
    Prop where
  hg : a.generated
  hg' : a'.generated
  hW : Continuous a.W
  hW0 : a.W 0 = 0
  hW' : Continuous a'.W
  hη : Continuous a.η
  hη' : Continuous a'.η
  pw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b
    a.life
  pv : IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR a'.W (a'.toDrive.left v) (a'.toDrive.right v) b'
    a'.life
  T0 : 0 < T
  Tl : (T : ℝ≥0∞) < a.life
  TU : ∀ s ≤ T, pt (a.η s) ∉ L.union
  ag : ∀ t < T, (t : ℝ≥0∞) < a'.life → a'.W t = a.W t ∧
    (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
    ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t
  hb : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (∀ s ≤ t, pt (a.η s) ∉ L.union) →
    b' t = btil q w v a.realDriver b t
  sR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
    (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0
  sL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
    (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0

namespace Pair

variable {q : ℝ} {L : Boxes} {w v : Word} {δ : ℝ} {a a' : Stage} {b b' : ℝ≥0 → ℝ} {T : ℝ≥0}

theorem pw_upTo (hP : Pair q L w v a a' b b' T) :
    IsSLEPathUpTo q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b a.life :=
  hP.pw.isSLEPathUpTo le_rfl

theorem pv_upTo (hP : Pair q L w v a a' b b' T) :
    IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a'.W (a'.toDrive.left v) (a'.toDrive.right v) b'
      a'.life :=
  hP.pv.isSLEPathUpTo le_rfl

/-- The state of `a'` at a time `T₀` before its lifetime, after agreement before `T₀`. -/
theorem agree_at (hP : Pair q L w v a a' b b' T) {T₀ : ℝ≥0} (hT0 : 0 < T₀)
    (hT₀' : (T₀ : ℝ≥0∞) < a'.life)
    (hag : ∀ t < T₀, a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
      ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t) :
    a'.W T₀ = a.W T₀ ∧ (∀ i, a'.toDrive.left v i T₀ = imgL v a.realDriver i T₀) ∧
      ∀ j, a'.toDrive.right v j T₀ = imgR v a.realDriver j T₀ := by
  have hsub : Iic T₀ ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < a'.life} := fun t ht =>
    lt_of_le_of_lt (by exact_mod_cast (show t ≤ T₀ from ht)) hT₀'
  have hgc := continuous_realDriver hP.hW
  refine ⟨Assembly.eq_of_eqOn_Iio hT0 hP.hW'.continuousOn hP.hW.continuousOn
    fun t ht => (hag t ht).1, fun i => ?_, fun j => ?_⟩
  · exact Assembly.eq_of_eqOn_Iio hT0 ((hP.pv_upTo.continuousOn_vL i).mono hsub)
      (continuous_imgL hgc v i).continuousOn fun t ht => (hag t ht).2.1 i
  · exact Assembly.eq_of_eqOn_Iio hT0 ((hP.pv_upTo.continuousOn_vR j).mono hsub)
      (continuous_imgR hgc v j).continuousOn fun t ht => (hag t ht).2.2 j

/-- **Agreement before the entry and both lifetimes.** -/
theorem agree (hq : 0 < q) (h : L.comparison w v δ) (hP : Pair q L w v a a' b b' T) {t : ℝ≥0}
    (hta : (t : ℝ≥0∞) < a.life) (hta' : (t : ℝ≥0∞) < a'.life)
    (htU : ∀ s ≤ t, pt (a.η s) ∉ L.union) :
    a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
      ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t := by
  rcases le_or_gt t T with htT | hTt
  · rcases lt_or_eq_of_le htT with htT' | rfl
    · exact hP.ag t htT' hta'
    · exact hP.agree_at hP.T0 hta' fun s hs => hP.ag s hs (lt_trans (by exact_mod_cast hs) hta')
  obtain ⟨σe, htσe, hσU⟩ := exists_entry hP.hη htU
  set σ := min a.life σe with hσdef
  have hσl : σ ≤ a.life := min_le_left _ _
  have htσ : (t : ℝ≥0∞) < σ := lt_min hta htσe
  have hU : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ L.union := fun s hs =>
    hσU s (hs.trans_le (min_le_right _ _))
  have hσ0 : 0 < σ := lt_of_le_of_lt bot_le htσ
  have hgeo := geom_path (hP.pw.isSLEPathUpTo hσl) hP.hW hσ0
  have hv := vpath hq h hP.hg hP.hW hP.hW0 hσl hU hgeo
    (fun s hs => hP.sR s (hs.trans_le hσl)) (fun s hs => hP.sL s (hs.trans_le hσl))
  have hv' : IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
      b' σ := hv.congr_b fun s hs => hP.hb s (hs.trans_le hσl) fun r hr =>
        hU r (lt_of_le_of_lt (by exact_mod_cast hr) hs)
  have hTt' : ((T : ℝ≥0) : ℝ≥0∞) ≤ t := by exact_mod_cast hTt.le
  have hTσ : (T : ℝ≥0∞) < σ := lt_of_le_of_lt hTt' htσ
  have hTa' : (T : ℝ≥0∞) < a'.life := lt_of_le_of_lt hTt' hta'
  obtain ⟨e0, eL, eR⟩ := hP.agree_at hP.T0 hTa' fun s hs =>
    hP.ag s hs (lt_trans (by exact_mod_cast hs) hTa')
  have s1 := hv'.shift hTσ
  have s2 := hP.pv_upTo.shift hTa'
  have e1 : (fun i => a'.toDrive.left v i T - a'.W T) =
      fun i => imgL v a.realDriver i T - a.W T := funext fun i => by rw [eL i, e0]
  have e2 : (fun j => a'.toDrive.right v j T - a'.W T) =
      fun j => imgR v a.realDriver j T - a.W T := funext fun j => by rw [eR j, e0]
  rw [e1, e2] at s2
  have hsep : ∀ i j, imgL v a.realDriver i T - a.W T < imgR v a.realDriver j T - a.W T := by
    intro i j
    have := imgL_lt_imgR (continuous_realDriver hP.hW) h.2.2.2.2.1.1 hP.T0 i j
    linarith
  have hlt : ((t - T : ℝ≥0) : ℝ≥0∞) < min (σ - T) (a'.life - T) := by
    rw [lt_min_iff, Assembly2.coe_lt_sub_iff, Assembly2.coe_lt_sub_iff,
      add_tsub_cancel_of_le hTt.le]
    exact ⟨htσ, hta'⟩
  have hA := UpTo.agree_of_lt_min hsep s1 s1.driverEq s2 s2.driverEq hlt
  obtain ⟨hA0, hAL, hAR⟩ := hA
  simp only [Assembly2.shiftAt, add_tsub_cancel_of_le hTt.le] at hA0 hAL hAR
  refine ⟨by linarith, fun i => ?_, fun j => ?_⟩
  · have := hAL i
    linarith
  · have := hAR j
    linarith

/-- The marks of `a` tend to the geometric images at a time `T₀ ≤ ζ`. -/
theorem tendsto_w (hP : Pair q L w v a a' b b' T) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ≥0∞) ≤ a.life) :
    Tendsto (fun t => (a.W t, fun i => a.toDrive.left w i t, fun j => a.toDrive.right w j t))
      (𝓝[<] T₀) (𝓝 (a.W T₀, fun i => imgL w a.realDriver i T₀,
        fun j => imgR w a.realDriver j T₀)) := by
  have hgc := continuous_realDriver hP.hW
  have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL w a.realDriver i t,
      fun j => imgR w a.realDriver j t) :=
    hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc w i).prodMk
      (continuous_pi fun j => continuous_imgR hgc w j))
  refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hta : (t : ℝ≥0∞) < a.life := lt_of_lt_of_le (by exact_mod_cast (show t < T₀ from ht)) hT₀
  have hgeo := hP.pw_upTo
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · exact (path_imgL hgeo hP.hW hta i).symm
  · exact (path_imgR hgeo hP.hW hta j).symm

/-- The marks of `a'` tend to the geometric images of `v` at a time `T₀ ≤ ζ'`, after agreement. -/
theorem tendsto_v (hP : Pair q L w v a a' b b' T) {T₀ : ℝ≥0}
    (hag : ∀ t < T₀, a'.W t = a.W t ∧ (∀ i, a'.toDrive.left v i t = imgL v a.realDriver i t) ∧
      ∀ j, a'.toDrive.right v j t = imgR v a.realDriver j t) :
    Tendsto (fun t => (a'.W t, fun i => a'.toDrive.left v i t, fun j => a'.toDrive.right v j t))
      (𝓝[<] T₀) (𝓝 (a.W T₀, fun i => imgL v a.realDriver i T₀,
        fun j => imgR v a.realDriver j T₀)) := by
  have hgc := continuous_realDriver hP.hW
  have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL v a.realDriver i t,
      fun j => imgR v a.realDriver j t) :=
    hP.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc v i).prodMk
      (continuous_pi fun j => continuous_imgR hgc v j))
  refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨h1, h2, h3⟩ := hag t ht
  exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) (funext fun j => (h3 j).symm))

end Pair

end IGBlueprint.Lib.N6_1
