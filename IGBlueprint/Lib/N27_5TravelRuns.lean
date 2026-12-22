import IGBlueprint.Lib.N27_5SeedRun
import IGBlueprint.Lib.N27_5SitesRuns
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_1ClosedCurveMap

/-!
# A run through a curve gives a run through each of its parts after a chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped unitInterval

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

theorem continuousOn_run (c : Curve) : ContinuousOn c.run unitInterval := by
  refine continuousOn_iff_continuous_restrict.2 ?_
  change Continuous fun u : unitInterval => c.run u
  have h : (fun u : unitInterval => c.run u) = c.rep := funext fun u => N17_2Chart.run_coe c u
  rw [h]
  exact c.rep.continuous

theorem map_ofFun_on {γ : ℝ → Sph} (hγ : ContinuousOn γ unitInterval) {g : Sph → Sph}
    {K : Set Sph} (hK : IsCompact K) (hg : ContinuousOn g K) (hγK : MapsTo γ unitInterval K) :
    (Curve.ofFun γ).map g = Curve.ofFun (g ∘ γ) := by
  set q : RawCurve := ⟨fun t => γ t, hγ.comp_continuous continuous_subtype_val Subtype.prop⟩
    with hq
  have h1 : Curve.ofFun γ = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw (q := q) fun u => rfl
  have hqK : ∀ u, q u ∈ K := fun u => hγK u.2
  rw [h1, N17_2Chart.map_ofRaw hK hqK hg]
  exact (N1_2.ofFun_eq_ofRaw (q := N17_2Chart.comp g q hg hqK) fun u => rfl).symm

/-- A run of `c` through `J` gives, after a chart, a run through each part of `J`. -/
theorem runs_map {D E : Window} {c J : Curve} (hJn : J.Nontrivial) {g : Sph → Sph}
    {K : Set Sph} (hK : IsCompact K) (hg : ContinuousOn g K) (hgi : InjOn g K)
    (hcK : c.trace ⊆ K) (hmap : MapsTo g (K ∩ onSphere D) (onSphere E))
    (h : Runs D c J) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Runs E (c.map g) ((J.part u v).map g) := by
  obtain ⟨s, t, hs, hst, ht, hD, hdis, hinj, hpart⟩ := h
  have hrun := continuousOn_run c
  have hrK : MapsTo c.run unitInterval K := fun y hy => hcK (mem_image_of_mem _ hy)
  have haff : ∀ {a b : ℝ}, a ∈ unitInterval → b ∈ unitInterval → a ≤ b →
      MapsTo (fun r => a + (b - a) * r) unitInterval unitInterval :=
    fun ha hb hab r hr => StrongMarkov.affine_mem ha hb hab hr
  have hsI : s ∈ unitInterval := ⟨hs.le, (hst.trans ht).le⟩
  have htI : t ∈ unitInterval := ⟨(hs.trans hst).le, ht.le⟩
  have hJc : ContinuousOn (fun r => c.run (s + (t - s) * r)) unitInterval :=
    hrun.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (haff hsI htI hst.le)
  set q : RawCurve := ⟨fun r => c.run (s + (t - s) * r),
    hJc.comp_continuous continuous_subtype_val Subtype.prop⟩ with hq
  have hJq : J = Curve.ofRaw q :=
    hpart.symm.trans (N1_2.ofFun_eq_ofRaw (q := q) fun r => rfl)
  have hqx : ∀ x ∈ unitInterval, q (projIcc 0 1 zero_le_one x) = c.run (s + (t - s) * x) := by
    intro x hx
    rw [projIcc_of_mem zero_le_one hx]
    rfl
  have hqinj : InjOn (fun x => c.run (s + (t - s) * x)) unitInterval := by
    intro x hx y hy he
    have hmem : ∀ r ∈ unitInterval, s + (t - s) * r ∈ Icc s t := fun r hr =>
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    have h2 := hinj (hmem x hx) (hmem y hy) he
    have h3 : (t - s) * x = (t - s) * y := by linarith
    exact mul_left_cancel₀ (sub_ne_zero.2 hst.ne') h3
  have h01 : c.run (s + (t - s) * 0) ≠ c.run (s + (t - s) * 1) := fun he =>
    zero_ne_one (hqinj unitInterval.zero_mem unitInterval.one_mem he)
  have hL : 0 < Curve.clock q 1 := by
    rcases (N4_3Rep.clock_nonneg q 1).lt_or_eq with h | h
    · exact h
    exfalso
    have h4 := N4_3Rep.eq_of_clock_eq q (a := ⟨0, unitInterval.zero_mem⟩)
      (b := ⟨1, unitInterval.one_mem⟩) zero_le_one (by
        rw [show (⟨1, unitInterval.one_mem⟩ : I) = 1 from rfl, ← h]
        exact N4_3Rep.clock_zero q)
    exact h01 h4
  have hphr : ∀ a ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc u 1, w ∈ Icc (StrongMarkov.phr q 0) (StrongMarkov.phr q 1) := by
    intro _ _ w hw
    rw [StrongMarkov.phr_zero hL, StrongMarkov.phr_one hL]
    exact ⟨hu.trans hw.1, hw.2⟩
  have hivt : ∀ w ∈ Icc (0 : ℝ) 1, ∃ a ∈ unitInterval, StrongMarkov.phr q a = w := by
    intro w hw
    have h := intermediate_value_Icc (zero_le_one' ℝ)
      (StrongMarkov.continuous_phr q).continuousOn
    rw [StrongMarkov.phr_zero hL, StrongMarkov.phr_one hL] at h
    exact h hw
  obtain ⟨a, ha, hau⟩ := hivt u ⟨hu, (huv.trans_le hv).le⟩
  obtain ⟨b, hb, hbv⟩ := hivt v ⟨hu.trans huv.le, hv⟩
  have hab : a < b := by
    refine lt_of_not_ge fun hle => ?_
    have h := StrongMarkov.monotone_phr q hle
    rw [hau, hbv] at h
    exact absurd huv (not_lt.2 h)
  set x1 : ℝ := s + (t - s) * a with hx1
  set x2 : ℝ := s + (t - s) * b with hx2
  have hsx1 : s ≤ x1 := by nlinarith [ha.1]
  have hx12 : x1 < x2 := by nlinarith
  have hx2t : x2 ≤ t := by nlinarith [hb.2]
  have hx1I : x1 ∈ unitInterval := ⟨hs.le.trans hsx1, (hx12.le.trans hx2t).trans ht.le⟩
  have hx2I : x2 ∈ unitInterval := ⟨(hs.le.trans hsx1).trans hx12.le, hx2t.trans ht.le⟩
  have hJuv : J.part u v = Curve.ofFun (fun r => c.run (x1 + (x2 - x1) * r)) := by
    rw [← hau, ← hbv, hJq, StrongMarkov.part_ofRaw hL ha hb hab.le]
    refine N5_2.ofFun_congr fun r hr => ?_
    change q (projIcc 0 1 zero_le_one (a + (b - a) * r)) = c.run (x1 + (x2 - x1) * r)
    rw [hqx _ (StrongMarkov.affine_mem ha hb hab.le hr)]
    congr 1
    rw [hx1, hx2]
    ring
  have hγ : ContinuousOn (fun r => c.run (x1 + (x2 - x1) * r)) unitInterval :=
    hrun.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (haff hx1I hx2I hx12.le)
  have hγK : MapsTo (fun r => c.run (x1 + (x2 - x1) * r)) unitInterval K :=
    fun r hr => hrK (haff hx1I hx2I hx12.le hr)
  have hJ' : (J.part u v).map g = Curve.ofFun (fun r => g (c.run (x1 + (x2 - x1) * r))) := by
    rw [hJuv, map_ofFun_on hγ hK hg hγK]
    rfl
  have htr : ((J.part u v).map g).trace ⊆ g '' (c.run '' Icc x1 x2) := by
    rw [hJ']
    change (Curve.ofFun (g ∘ fun r => c.run (x1 + (x2 - x1) * r))).trace ⊆ _
    rw [N4_1.trace_ofFun_closed (hg.comp hγ hγK)]
    rintro _ ⟨r, hr, rfl⟩
    refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
    exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hJtr : ∀ w ∈ Icc x1 x2, c.run w ∈ J.trace := by
    intro w hw
    rw [← hpart]
    change c.run w ∈ (Curve.ofFun fun r => c.run (s + (t - s) * r)).trace
    rw [N4_1.trace_ofFun_closed hJc]
    have hts : 0 < t - s := sub_pos.2 hst
    refine ⟨(w - s) / (t - s), ⟨div_nonneg (by linarith [hw.1]) hts.le,
      (div_le_one hts).2 (by linarith [hw.2])⟩, ?_⟩
    change c.run (s + (t - s) * ((w - s) / (t - s))) = c.run w
    rw [mul_div_cancel₀ _ hts.ne', add_sub_cancel]
  have hI : ∀ y ∈ Icc (0 : ℝ) x2, y ∈ unitInterval := fun y hy => ⟨hy.1, hy.2.trans hx2I.2⟩
  have hQ : ContinuousOn (fun y => g (c.run y)) unitInterval := hg.comp hrun hrK
  refine runs_ofFun (Q := fun y => g (c.run y)) hQ (x1 := x1) (x2 := x2)
    (hs.trans_le hsx1) hx12 (hx2t.trans_lt ht) ?_ ?_ ?_ ?_ ?_ hJ'.symm
  · intro he
    have h1 := hgi (hrK unitInterval.zero_mem) (hrK hx1I) he
    refine Set.disjoint_left.1 hdis (mem_image_of_mem c.run (show (0 : ℝ) ∈ Ico 0 s from
      ⟨le_rfl, hs⟩)) ?_
    rw [h1]
    exact hJtr x1 (left_mem_Icc.2 hx12.le)
  · have hcn : c.Nontrivial := by
      refine hJn.mono ?_
      rw [← hpart]
      change (Curve.ofFun fun r => c.run (s + (t - s) * r)).trace ⊆ c.trace
      rw [N4_1.trace_ofFun_closed hJc]
      rintro _ ⟨r, hr, rfl⟩
      exact mem_image_of_mem _ (haff hsI htI hst.le hr)
    have hx2lt : (⟨x2, hx2I⟩ : I) < 1 := hx2t.trans_lt ht
    obtain ⟨y, hy, hne⟩ := rep_no_constant hcn ⟨x2, hx2I⟩ 1 hx2lt
    refine ⟨y, ⟨hy.1, hy.2⟩, fun he => hne ?_⟩
    have h1 := hgi (hrK hx2I) (hrK y.2) he
    rw [N17_2Chart.run_coe c y, show c.run x2 = c.rep ⟨x2, hx2I⟩ from
      N17_2Chart.run_coe c ⟨x2, hx2I⟩] at h1
    exact h1.symm
  · intro y hy
    exact hmap ⟨hrK (hI y hy), hD ⟨hy.1, hy.2.trans hx2t⟩⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hmem
    obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := htr hmem
    have hyI : y ∈ unitInterval := ⟨hy.1, (hy.2.le.trans hx1I.2)⟩
    have hwI : w ∈ unitInterval := ⟨hx1I.1.trans hw.1, hw.2.trans hx2I.2⟩
    have h1 : c.run w = c.run y := hgi (hrK hwI) (hrK hyI) he
    by_cases hys : y < s
    · refine Set.disjoint_left.1 hdis (mem_image_of_mem c.run (show y ∈ Ico 0 s from
        ⟨hy.1, hys⟩)) ?_
      rw [← h1]
      exact hJtr w hw
    · have h2 := hinj ⟨not_lt.1 hys, hy.2.le.trans (hx12.le.trans hx2t)⟩
        ⟨hsx1.trans hw.1, hw.2.trans hx2t⟩ h1.symm
      exact absurd hy.2 (not_lt.2 (h2 ▸ hw.1))
  · intro y hy y' hy' he
    have hm : ∀ z ∈ Icc x1 x2, z ∈ unitInterval := fun z hz =>
      ⟨hx1I.1.trans hz.1, hz.2.trans hx2I.2⟩
    have h1 := hgi (hrK (hm y hy)) (hrK (hm y' hy')) he
    exact hinj ⟨hsx1.trans hy.1, hy.2.trans hx2t⟩ ⟨hsx1.trans hy'.1, hy'.2.trans hx2t⟩ h1

end IGBlueprint.Lib.N27_5
