import IGBlueprint.Lib.N78_MxhAsm
import IGBlueprint.Lib.N10_7FinZip
import IGBlueprint.Lib.N15_1Grow

/-!
# Node 78.1, `PieceStep`: the rest of a chord after a time, read in the slit half-plane

`not_still`: a curve which is no point is constant on no interval. `sees_rest`: if the image of `e` under the chart of the slit is the rest of a chord which sees the
half-plane, then `e` is a simple curve which sees the half-plane. `rest_stage`: this for the restarted path of a stage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Myo
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mxh (Sees)
open IGBlueprint.Lib.StrongMarkov (GoodSt segChart cl rpathAt)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)

attribute [-instance] IGBlueprint.curveTopology

/-- A curve which is constant on an interval is a point. -/
theorem not_still {c : Curve} (hc : c.start ≠ c.finish) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ¬ ∀ r ∈ Icc a b, c.run r = c.run a := by
  intro h
  have h1 := N15_1.const_of_const_on (q := c.rep) (CurveRepMeasurable.cs_iff.1 (CurveRepMeasurable.rep_mem c)) (s₁ := ⟨a, ha, hab.le.trans hb⟩) (s₂ := ⟨b, ha.trans hab.le, hb⟩)
    hab (fun x h1 h2 => by
      rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]; exact h x ⟨h1, h2⟩) 1
  rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep] at h1
  exact hc h1.symm

/-- **The rest of a chord in the chart of the slit.** -/
theorem sees_rest {σ : SphereMap} (hs : N10_7Fin.Zp σ) {e Z : Curve} (he : e.trace ⊆ closure half) (e0 : e.start = pt 0) (hZ : Sees Z) {u : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (hm : e.map σ = Z.part u 1) (hU : IsComp (half \ Z.run '' Icc 0 u) (σ '' half)) : Sees e := by
  have hr : ∀ t ∈ Icc (0:ℝ) 1, e.run t ∈ closure half := fun t ht => he ⟨t, ht, rfl⟩
  have ce := N17_2Window.continuous_run e
  obtain ⟨φ, hφ⟩ := exists_clocked (F := fun t => σ (e.run t)) (hs.cont.comp ce.continuousOn hr)
  have pos : ∀ s ∈ Icc (0:ℝ) 1, u + (1 - u) * s ∈ Icc (0:ℝ) 1 := fun s h => by
    constructor <;> nlinarith [hu.1, hu.2, h.1, h.2]
  obtain ⟨ψ, hψ⟩ := exists_clocked (F := fun s => Z.run (u + (1 - u) * s)) ((N17_2Window.continuous_run Z).comp (by fun_prop)).continuousOn
  have hd : 0 < 1 - u := sub_pos.2 hu.2
  have strict : StrictMonoOn ψ (Icc 0 1) := hψ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun h => by
    have := hZ.1 (pos b ⟨ha.trans hab.le, hb⟩) (pos a ⟨ha, hab.le.trans hb⟩) h
    nlinarith⟩
  have key : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, φ t = ψ s → σ (e.run t) = Z.run (u + (1 - u) * s) := fun t ht s hs' h => by
    rw [← hφ.run t ht, ← hψ.run s hs', h]
    exact congrArg (fun c : Curve => c.run (ψ s)) hm
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have sW : (e.map σ).Simple := by rw [hm]; exact N4_5B.simple_part hZ.1 hu.1.le hu.2 le_rfl
  have ne : e.start ≠ e.finish := fun h => by
    have h1 : (e.map σ).run (φ 0) = (e.map σ).run (φ 1) := (hφ.run 0 m0).trans ((congrArg σ h).trans (hφ.run 1 m1).symm)
    have h2 := sW (hφ.maps m0) (hφ.maps m1) h1
    obtain ⟨a, ha, ea⟩ := hφ.surj m0
    obtain ⟨b, hb, eb⟩ := hφ.surj m1
    have h3 := hφ.mono m0 ha ha.1
    have h4 := hφ.mono hb m1 hb.2
    linarith
  have up : StrictMonoOn φ (Icc 0 1) := by
    intro a ha b hb hab
    refine lt_of_le_of_ne (hφ.mono ha hb hab.le) fun h => ?_
    have hc : ∀ r ∈ Icc a b, σ (e.run r) = σ (e.run a) := fun r hr' => by
      have hrI : r ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hr'.1, hr'.2.trans hb.2⟩
      have : φ r = φ a := le_antisymm ((hφ.mono hrI hb hr'.2).trans h.symm.le) (hφ.mono ha hrI hr'.1)
      rw [← hφ.run r hrI, ← hφ.run a ha, this]
    have hS := hs.fib (σ (e.run a)) (e.run '' Icc a b) (by
      rintro _ ⟨r, hr', rfl⟩
      exact ⟨hr r ⟨ha.1.trans hr'.1, hr'.2.trans hb.2⟩, hc r hr'⟩) (isPreconnected_Icc.image _ ce.continuousOn)
    exact not_still ne ha.1 hab hb.2 fun r hr' => hS ⟨r, hr', rfl⟩ ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
  refine ⟨fun a ha b hb h => ?_, e0, he, fun a b ha hab hb => ?_⟩
  · refine up.injOn ha hb (sW (hφ.maps ha) (hφ.maps hb) ?_)
    exact (hφ.run a ha).trans ((congrArg σ h).trans (hφ.run b hb).symm)
  · have ma : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.le.trans hb⟩
    have mb : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab.le, hb⟩
    obtain ⟨x, hx, ex⟩ := hψ.surj (hφ.maps ma)
    obtain ⟨y, hy, ey⟩ := hψ.surj (hφ.maps mb)
    have hxy : x < y := by
      refine (strict.lt_iff_lt hx hy).1 ?_
      rw [ex, ey]; exact up ma mb hab
    obtain ⟨r, hr', hh⟩ := hZ.2.2.2 (u + (1 - u) * x) (u + (1 - u) * y) (pos x hx).1 (by nlinarith) (pos y hy).2
    set s := (r - u) / (1 - u) with hsd
    have es : u + (1 - u) * s = r := by rw [hsd]; field_simp; ring
    have s1 : x < s := by rw [hsd, lt_div_iff₀ hd]; nlinarith [hr'.1]
    have s2 : s < y := by rw [hsd, div_lt_iff₀ hd]; nlinarith [hr'.2]
    have ms : s ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans s1.le, s2.le.trans hy.2⟩
    obtain ⟨t, ht, et⟩ := hφ.surj (hψ.maps ms)
    have t1 : a < t := (up.lt_iff_lt ma ht).1 (by rw [et, ← ex]; exact strict hx ms s1)
    have t2 : t < b := (up.lt_iff_lt ht mb).1 (by rw [et, ← ey]; exact strict ms hy s2)
    refine ⟨t, ⟨t1, t2⟩, ?_⟩
    have h1 : σ (e.run t) = Z.run r := by rw [key t ht s ms et, es]
    have ur : u < r := by rw [← es]; nlinarith [hx.1.trans_lt s1]
    have h2 : σ (e.run t) ∈ half \ Z.run '' Icc 0 u := by
      rw [h1]
      refine ⟨hh, ?_⟩
      rintro ⟨v, hv, h3⟩
      have := hZ.1 ⟨hv.1, hv.2.trans hu.2.le⟩ (es ▸ pos s ms) h3
      linarith [hv.2]
    obtain ⟨q, hq, h3⟩ := N78_Mwc.comp_closed hU (hs.cont.image_closure ⟨_, hr t ht, rfl⟩) h2
    rw [hs.uni _ (hr t ht) q hq h3.symm]
    exact hq

/-- **The rest of the path of a stage.** -/
theorem rest_stage {a : Stage} (ha : a ∈ GoodSt) (hZ : Sees a.path) {t : ℝ≥0} (ht : 0 < t) (h1 : cl a t ∈ Ioo (0:ℝ) 1) :
    ∃ e : Curve, Sees e ∧ e.finish = pole ∧ a.path.part (cl a t) 1 = e.map (segChart (a.segment t)) := by
  set e := rpathAt Word.bare (fun _ => t) a with hed
  have hm := cl a t |> fun _ => Ioo_subset_Icc_self h1
  have he : e.trace ⊆ closure half := StrongMarkov.rpath_trace _ ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  have hseg := StrongMarkov.segment_eq_part ha.1 ha.2.1 t
  have hfin : a.path.finish = pole := StrongMarkov.path_finish' ha.1 ha.2.1
  have hL : 0 < N1_1.Lc a.path := N1_1.Lc_pos_of_ne (by rw [hZ.2.1, hfin]; exact OnePoint.coe_ne_infty _)
  have e1 : a.path.part (cl a t) 1 = e.map (a.zipChart t) := by
    rw [← N1_1.after_part _ hm hL, ← hseg]
    exact StrongMarkov.future_eq_map Word.bare ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  obtain ⟨hz, -, -, hp, -, -⟩ := N10_7Fin.zp_stage (a := a) ⟨ha.1, ha.2.2.1.1, ha.2.2.2⟩ ht (by rw [ha.2.1]; exact ENNReal.coe_lt_top)
  obtain ⟨U, hU, hc⟩ := StrongMarkov.zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  rw [← hc.1.1.2.2.1.image_eq, hseg, N15_1.trace_part _ le_rfl hm.1 hm.2] at hU
  refine ⟨e, sees_rest hz he (LiftedFuture.rpath_start _ ha t) hZ h1 e1.symm hU, ?_, ?_⟩
  · refine hp _ (he ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) ?_
    have h2 := congrArg Curve.finish e1
    rw [N60_4Fin.part_finish, N63_6Fin.finish_mapK (hz.cont.mono he)] at h2
    exact h2.symm.trans hfin
  · rw [e1]
    exact (StrongMarkov.map_congr_half (StrongMarkov.segChart_spec ha ht) he).symm

end IGBlueprint.Lib.N78_Myo
