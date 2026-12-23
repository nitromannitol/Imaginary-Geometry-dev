import IGBlueprint.Lib.N43_1FinRep
import IGBlueprint.Lib.N30_1RayPrefix
import IGBlueprint.Lib.N28_2FinAtlas

/-!
# Node 43.1: the stopped traces of one ray

`Trk β z T`: a path `β` which comes from `z` and is continuous up to `T`; `Trk.crv` is its directed
curve. Exponential times are its raw clock: `Trk.at`, `Trk.arc`, `Trk.pre`. `repF_arc`: an arc which
is an arc of `β` after a first piece is represented by the curve of `β` (`RepF`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N30_1PrefixParts (prefixRaw prefixParam)
open IGBlueprint.Lib.N28_2Fin (arc)

local notation "I" => unitInterval

theorem prefix_refl (c : Curve) : c.Prefix c := by
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [part_eq_partOf]
  have : partOf c.rep 0 1 = c.rep := by
    ext u
    show c.rep (projIcc 0 1 zero_le_one (0 + (1 - 0) * (u : ℝ))) = _
    rw [zero_add, sub_zero, one_mul, projIcc_val]
  rw [this, ofRaw_rep]

structure Trk (β : ℝ → ℂ) (z : ℂ) (T : ℝ) : Prop where
  cont : ContinuousOn β (Iic T)
  bot : Tendsto β atBot (𝓝 z)

namespace Trk

variable {β β' : ℝ → ℂ} {z : ℂ} {T S t w : ℝ}

def raw (h : Trk β z T) : RawCurve := prefixRaw β z T h.cont h.bot
def crv (h : Trk β z T) : Curve := Curve.ofRaw h.raw

theorem mono (h : Trk β z T) (hS : S ≤ T) : Trk β z S := ⟨h.cont.mono (Iic_subset_Iic.2 hS), h.bot⟩

theorem ex_raw (h : Trk β z T) {x : ℝ} (hx : x ∈ I) : ex h.raw x = pt (prefixParam β z T x) := by
  unfold ex; rw [projIcc_of_mem zero_le_one hx]; rfl

/-- The raw time of a capacity time. -/
def ti (T t : ℝ) : ℝ := Real.exp (t - T)

theorem ti_mem (ht : t ≤ T) : ti T t ∈ I := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
theorem ti_pos : 0 < ti T t := Real.exp_pos _
theorem ti_le (h : t ≤ w) : ti T t ≤ ti T w := Real.exp_le_exp.2 (by linarith)
theorem ti_lt (h : t < w) : ti T t < ti T w := Real.exp_lt_exp.2 (by linarith)

theorem exists_ti {x : ℝ} (hx : x ∈ I) (h0 : 0 < x) : ∃ t ≤ T, ti T t = x :=
  ⟨T + Real.log x, by linarith [Real.log_nonpos hx.1 hx.2], by
    unfold ti; rw [add_sub_cancel_left, Real.exp_log h0]⟩

theorem ti_lt_iff : ti T t < ti T w ↔ t < w := by unfold ti; rw [Real.exp_lt_exp]; constructor <;> intro <;> linarith
theorem ti_le_iff : ti T t ≤ ti T w ↔ t ≤ w := by unfold ti; rw [Real.exp_le_exp]; constructor <;> intro <;> linarith

/-- The raw curve at an exponential time. -/
theorem at_ti (h : Trk β z T) (ht : t ≤ T) : ex h.raw (ti T t) = pt (β t) := by
  rw [h.ex_raw (ti_mem ht)]
  unfold prefixParam
  rw [ite_eq_right (not_le.2 ti_pos)]
  unfold ti
  rw [Real.log_exp, add_sub_cancel]

theorem at_zero (h : Trk β z T) : ex h.raw 0 = pt z := by
  rw [h.ex_raw ⟨le_rfl, zero_le_one⟩]; unfold prefixParam; rw [ite_eq_left le_rfl]

/-- **An arc is a part of the curve.** -/
theorem ofRaw_arc (h : Trk β z T) (htw : t < w) (hw : w ≤ T) :
    Curve.ofRaw (partOf h.raw (ti T t) (ti T w)) = arc β t w := by
  set A := ti T t with hA
  set B := ti T w with hB
  have hAB : A < B := ti_lt htw
  set φ : ℝ → ℝ := fun r => (ti T (t + (w - t) * r) - A) / (B - A) with hφ
  have hBA : 0 < B - A := sub_pos.2 hAB
  have key : ∀ r, A + (B - A) * φ r = ti T (t + (w - t) * r) := fun r => by
    simp only [hφ]; field_simp; ring
  have hF : ContinuousOn (ex (partOf h.raw A B)) I := (continuous_ex _).continuousOn
  have hr : ∀ r ∈ I, t ≤ t + (w - t) * r ∧ t + (w - t) * r ≤ w := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hmap : ∀ r ∈ I, φ r ∈ I := fun r hr' =>
    ⟨div_nonneg (sub_nonneg.2 (ti_le (hr r hr').1)) hBA.le,
      (div_le_one hBA).2 (sub_le_sub_right (ti_le (hr r hr').2) _)⟩
  have hc : ContinuousOn φ I := by
    refine Continuous.continuousOn ?_
    simp only [hφ, ti]
    fun_prop
  have hm : MonotoneOn φ I := fun x _ y _ hxy =>
    div_le_div_of_nonneg_right (sub_le_sub_right (ti_le (by nlinarith)) _) hBA.le
  have h0 : φ 0 = 0 := by simp [hφ, hA]
  have h1 : φ 1 = 1 := by
    simp only [hφ, mul_one, add_sub_cancel]; exact div_self hBA.ne'
  have h2 := ofFun_comp' hF hmap hc hm h0 h1
  have h3 : Curve.ofFun (ex (partOf h.raw A B)) = Curve.ofRaw (partOf h.raw A B) :=
    N17_2Chart.ofFun_eq fun u => (ex_coe _ u).symm
  rw [← h3, ← h2]
  refine N6_3.ofFun_congr fun r hr' => ?_
  show ex (partOf h.raw A B) (φ r) = pt (β (t + (w - t) * r))
  rw [ex_partOf _ (hmap r hr'), key, h.at_ti ((hr r hr').2.trans hw)]

/-- An earlier stop gives a prefix. -/
theorem raw_mono (h : Trk β z T) (hS : S ≤ T) : (h.mono hS).raw = partOf h.raw 0 (ti T S) := by
  ext u
  have h1 : partOf h.raw 0 (ti T S) u = ex h.raw (ti T S * u) := by
    show h.raw (projIcc 0 1 _ (0 + (ti T S - 0) * u)) = _
    rw [zero_add, sub_zero]; rfl
  have h2 : (h.mono hS).raw u = ex (h.mono hS).raw u := (ex_coe _ u).symm
  rw [h1, h2]
  rcases u.2.1.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, at_zero, at_zero]
  · obtain ⟨t, ht, h3⟩ := exists_ti (T := S) u.2 h0
    rw [← h3, at_ti _ ht]
    have : ti T S * ti S t = ti T t := by unfold ti; rw [← Real.exp_add]; congr 1; ring
    rw [this, h.at_ti (ht.trans hS)]

theorem prefix_of_raw (q : RawCurve) {a : ℝ} (ha : a ∈ I) :
    (Curve.ofRaw (partOf q 0 a)).Prefix (Curve.ofRaw q) := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  by_cases hL : 0 < Curve.clock q 1
  · refine ⟨phr q a, phr_mem _ _, ?_⟩
    have h1 := part_ofRaw hL h0 ha ha.1
    rw [phr_zero hL] at h1
    rw [h1]
    exact N17_2Chart.ofFun_eq fun u => rfl
  · have h1 := const_of_clock hL
    have h2 : partOf q 0 a = q := by ext u; exact (h1 _).trans (h1 u).symm
    rw [h2]
    exact prefix_refl _

theorem pre (h : Trk β z T) (hS : S ≤ T) : (h.mono hS).crv.Prefix h.crv := by
  unfold crv; rw [h.raw_mono hS]; exact prefix_of_raw _ (ti_mem hS)

theorem raw_congr (h : Trk β z T) (h' : Trk β' z T) (he : EqOn β β' (Iic T)) : h.raw = h'.raw := by
  ext u
  rw [← ex_coe, ← ex_coe]
  rcases u.2.1.eq_or_lt with h0 | h0
  · rw [← h0, at_zero, at_zero]
  · obtain ⟨t, ht, h3⟩ := exists_ti (T := T) u.2 h0
    rw [← h3, at_ti _ ht, at_ti _ ht, he ht]

theorem trace_crv (h : Trk β z T) : h.crv.trace = pt '' insert z (β '' Iic T) := by
  show (Curve.ofRaw h.raw).trace = _
  rw [N15_3G1Cut.trace_ofRaw]
  exact N30_1PrefixParts.range_prefixRaw h.cont h.bot

end Trk

/-- **An arc which runs along a path is represented by the curve of the path.** -/
theorem repF_arc {α β : ℝ → ℂ} {z : ℂ} {T r v s t w : ℝ} {O : Set ℂ} (h : Trk β z T)
    (hrs : r < s) (hsv : s < v) (htw : t < w) (hw : w ≤ T) (hα : ContinuousOn α (Icc r v))
    (hi : InjOn α (Icc r v)) (hO : α '' Icc r s ⊆ O) (hβO : β '' Iic t ⊆ O) (hz : z ∈ O)
    (he : arc α s v = arc β t w) (hβ : InjOn β (Icc t w)) (hzt : ∀ y ∈ Icc t w, z ≠ β y)
    (hd : ∀ x < t, ∀ y ∈ Icc t w, β x ≠ β y) : RepF (pt '' O) (arc α r v) h.crv := by
  have hrv : r < v := hrs.trans hsv
  have hv0 : 0 < v - r := sub_pos.2 hrv
  rw [N28_2Fin.arc_eq hrv.le hα]
  set p := N27_3Fin.arcRaw α r v hrv.le hα with hp
  have hpx : ∀ x ∈ I, ex p x = pt (α (r + (v - r) * x)) := fun x hx => by
    unfold ex; rw [projIcc_of_mem zero_le_one hx]; rfl
  have hmem : ∀ x ∈ I, r + (v - r) * x ∈ Icc r v := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  set σ := (s - r) / (v - r) with hσ
  have hσI : σ ∈ I := ⟨div_nonneg (by linarith) hv0.le, (div_le_one hv0).2 (by linarith)⟩
  have hσe : r + (v - r) * σ = s := by rw [hσ]; field_simp; ring
  have ipt : Function.Injective pt := OnePoint.coe_injective
  have hpi : InjOn (ex p) I := fun x hx y hy hxy => by
    rw [hpx x hx, hpx y hy] at hxy
    have h1 := hi (hmem x hx) (hmem y hy) (ipt hxy)
    exact mul_left_cancel₀ hv0.ne' (add_left_cancel h1)
  have hti : ∀ {x : ℝ}, x ∈ Icc (Trk.ti T t) (Trk.ti T w) → ∃ y ∈ Icc t w, Trk.ti T y = x := fun {x} hx => by
    obtain ⟨y, hy, rfl⟩ := Trk.exists_ti (T := T) ⟨Trk.ti_pos.le.trans hx.1, hx.2.trans (Trk.ti_mem hw).2⟩
      (Trk.ti_pos.trans_le hx.1)
    exact ⟨y, ⟨Trk.ti_le_iff.1 hx.1, Trk.ti_le_iff.1 hx.2⟩, rfl⟩
  have htT : t ≤ T := htw.le.trans hw
  refine RepF.of_raw ⟨hpi, σ, Trk.ti T t, Trk.ti T w, ⟨hσI, Trk.ti_mem htT, Trk.ti_mem hw,
    Trk.ti_le htw.le, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxI : x ∈ I := ⟨hx.1, hx.2.trans hσI.2⟩
    rw [hpx x hxI]
    refine ⟨_, hO ⟨_, ⟨(hmem x hxI).1, ?_⟩, rfl⟩, rfl⟩
    rw [← hσe]; nlinarith [hx.2]
  · intro h1
    have h2 := hpi hσI h0I h1
    rw [h2] at hσe; linarith
  · intro h1
    have h2 := hpi hσI h1I h1
    rw [h2] at hσe; linarith
  · rintro _ ⟨x, hx, rfl⟩
    have hxI : x ∈ I := ⟨hx.1, hx.2.trans (Trk.ti_mem htT).2⟩
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [← h1, h.at_zero]; exact ⟨z, hz, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Trk.exists_ti (T := T) hxI h1
      rw [h.at_ti hy]
      exact ⟨_, hβO ⟨y, Trk.ti_le_iff.1 hx.2, rfl⟩, rfl⟩
  · rw [h.at_ti htT, h.at_zero]
    exact fun h1 => hzt t ⟨le_rfl, htw.le⟩ (ipt h1).symm
  · rw [h.ofRaw_arc htw hw, ← he]
    refine (N17_2Chart.ofFun_eq (p := partOf p σ 1) (F := fun x => pt (α (s + (v - s) * x))) fun u => ?_).symm
    show p (projIcc 0 1 zero_le_one (σ + (1 - σ) * u)) = _
    have h1 : σ + (1 - σ) * u ∈ I := ⟨by nlinarith [u.2.1, hσI.1, hσI.2], by nlinarith [u.2.2, hσI.1, hσI.2]⟩
    have h2 := hpx _ h1
    unfold ex at h2
    rw [h2]
    congr 2
    rw [← hσe]; ring
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := hti hx
    obtain ⟨b, hb, rfl⟩ := hti hy
    rw [h.at_ti (ha.2.trans hw), h.at_ti (hb.2.trans hw)] at hxy
    rw [hβ ha hb (ipt hxy)]
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨b, hb, rfl⟩ := hti hy
    rw [h.at_ti (hb.2.trans hw)] at hxy
    have hxI : x ∈ I := ⟨hx.1, hx.2.le.trans (Trk.ti_mem htT).2⟩
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [← h1, h.at_zero] at hxy; exact hzt b hb (ipt hxy).symm
    · obtain ⟨a, ha, rfl⟩ := Trk.exists_ti (T := T) hxI h1
      rw [h.at_ti ha] at hxy
      exact hd a (Trk.ti_lt_iff.1 hx.2) b hb (ipt hxy).symm

end IGBlueprint.Lib.N43_1Fin
