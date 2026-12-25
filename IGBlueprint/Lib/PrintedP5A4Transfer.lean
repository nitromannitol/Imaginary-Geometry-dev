import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.PrintedP5A4Appr

/-!
# IG IV, Theorem 1.7: the banks of a ray and of its record

The statement `OwnAppr` at the banks of a ray up to the time `T` reads only the record `e.absolute T`
(`ownAppr_absolute`), and a shift of the ray by `n` turns moves the constant by `n` periods (`ownAppr_addIndex`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N26_1Fin

/-- The converse of `banks_absolute`: banks of the record are banks of the ray. -/
theorem banks_of_absolute {e : PlaneRay} {T s : ℝ} (hs : s ≤ T) (p : Seed)
    (h0 : Tendsto e.η atBot (𝓝 0)) (hc : ContinuousOn e.η (Iic s)) (hb : (e.absolute T).hasBanks p s) :
    EqOn (e.mean p s) ((e.absolute T).mean p s) (e.outside s) ∧ e.hasBanks p s := by
  have htrace : (e.absolute T).trace s = e.trace s := by rw [trace_absolute, min_eq_right hs]
  have hout : (e.absolute T).outside s = e.outside s := by unfold PlaneRay.outside; rw [htrace]
  have hext : (e.absolute T).exterior s = e.exterior s := by rw [exterior_absolute, min_eq_right hs]
  have hlim (z : ℂ) (hz : z ∈ e.outside s) (hn : z ∉ e.exterior s) :
      Tendsto (fun t => e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 ((e.absolute T).mean p s z)) := by
    have hz0 : z ≠ 0 := fun h => hz (h.symm ▸ mem_insert 0 _)
    have hne := starts_exterior_of_tendsto h0 hz0
    have hle : e.loss z ≤ s :=
      csSup_le hne fun t ht => le_of_not_gt fun h => hn (unboundedComp_anti (trace_mono e h.le) ht)
    have hloss : (e.absolute T).loss z = e.loss z := by
      unfold PlaneRay.loss
      rw [exterior_times_absolute hs hn]
    have h := hb.2 z ⟨hout.symm ▸ hz, hext.symm ▸ hn⟩
    rw [hloss] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio (e.loss z))] with t ht
    exact congrFun (extMean_absolute ((mem_Iio.1 ht).le.trans (hle.trans hs)) p) z
  have hM : EqOn (e.mean p s) ((e.absolute T).mean p s) (e.outside s) := by
    intro z hz
    by_cases hn : z ∈ e.exterior s
    · unfold PlaneRay.mean
      rw [hext, if_pos hn, if_pos hn, extMean_absolute hs p]
    · have h := (hlim z hz hn).limUnder_eq
      simpa only [PlaneRay.mean, if_neg hn] using h
  refine ⟨hM, ?_, fun z hz => ?_⟩
  · intro z hz
    have hopen : IsOpen (e.outside s) := (isClosed_trace e s h0 hc).isOpen_compl
    have he : e.mean p s =ᶠ[𝓝 z] (e.absolute T).mean p s :=
      (show ∀ᶠ w in 𝓝 z, w ∈ e.outside s from hopen.mem_nhds hz).mono hM
    exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hb.1 z (hout.symm ▸ hz))
  · have h := hlim z hz.1 hz.2
    rwa [← hM hz.1] at h

/-- `OwnAppr` reads the record of the ray up to the time `T` only. -/
theorem ownAppr_absolute {U : Window} {z : ℂ} {c : ℝ} {p : Seed} {e : PlaneRay} {T : ℝ} {M : Fld U}
    (h0 : Tendsto e.η atBot (𝓝 0)) (hc : ContinuousOn e.η (Iic T)) :
    OwnAppr U z c p (e.absolute T) T M ↔ OwnAppr U z c p e T M := by
  have htrace : (e.absolute T).trace T = e.trace T := by rw [trace_absolute, min_self]
  have out : ∀ {f : ℂ → ℂ} {R : ℝ} {y : ℝ}, Appr (points U) ((· + z) '' e.trace T) f R → y ∈ Ioo (-R) R →
      ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), f w - z ∈ e.outside T := by
    intro f R y hf hy
    filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hy] with w hw
    exact fun h => (hf.maps hw).2 ⟨_, h, sub_add_cancel _ _⟩
  have key : e.hasBanks p T → EqOn ((e.absolute T).mean p T) (e.mean p T) (e.outside T) →
      ∀ (f : ℂ → ℂ) (R y : ℝ), Appr (points U) ((· + z) '' e.trace T) f R → y ∈ Ioo (-R) R →
      (Tendsto (fun w => hvalue M (f w) - ((e.absolute T).mean p T (f w - z) - c)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) ↔
        Tendsto (fun w => hvalue M (f w) - (e.mean p T (f w - z) - c)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)) := by
    intro _ hE f R y hf hy
    refine tendsto_congr' ((out hf hy).mono fun w hw => ?_)
    show _ - (_ - c) = _ - (_ - c)
    rw [hE hw]
  constructor
  · rintro ⟨hb, h⟩
    obtain ⟨hE, hb'⟩ := banks_of_absolute (le_refl T) p h0 hc hb
    refine ⟨hb', fun f R hf y hy => ?_⟩
    exact (key hb' hE.symm f R y hf hy).1 (h f R (htrace.symm ▸ hf) y hy)
  · rintro ⟨hb, h⟩
    obtain ⟨hE, hb'⟩ := banks_absolute (le_refl T) p h0 hc hb
    refine ⟨hb', fun f R hf y hy => ?_⟩
    rw [htrace] at hf
    exact (key hb hE f R y hf hy).2 (h f R hf y hy)

/-- A shift by `n` turns moves the constant by `n` periods. -/
theorem ownAppr_addIndex {U : Window} {z : ℂ} {c : ℝ} {p : Seed} (hq : 0 < p.q) {e : PlaneRay} {T : ℝ}
    {M : Fld U} (h0 : Tendsto e.η atBot (𝓝 0)) (hc : ContinuousOn e.η (Iic T)) (n : ℤ)
    (h : OwnAppr U z c p e T M) : OwnAppr U z (c + n * p.r) p (e.addIndex n) T M := by
  have hb' := hasBanks_addIndex e n p hq h.1 (isClosed_trace e T h0 hc).isOpen_compl
  refine ⟨hb', fun f R hf y hy => ?_⟩
  refine (h.2 f R hf y hy).congr' ?_
  filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hy] with w hw
  have ho : f w - z ∈ e.outside T := fun k => (hf.maps hw).2 ⟨_, k, sub_add_cancel _ _⟩
  rw [mean_addIndex e n p hq h.1 ho]
  ring

end IGBlueprint.PrintedP5
