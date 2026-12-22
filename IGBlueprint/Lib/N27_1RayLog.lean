import IGBlueprint.Lib.N27_1LiveSecants
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N29_1B

/-! Node 27.1 (igc-c2), interface e4, part (a″): **the terminal index of `Passage.ray`** from
stage regularity.

`Passage.ray U z γ k θ` projects the log line of `Ray.logPath (around U z) γ`. On every live
stretch `Iic (endTime n)` that path is the `tipLog` of stage `n`, once the stages agree in
driver and tip up to their end times (`logPath_eq`; consistency supplies the agreement,
`stepU_of_consistent`). So the hypotheses of `LiveSecants.exists_terminalIndex_project` come
from per-stage regularity:
* continuity of `tipLog`;
* `atTip` and `η ≠ 0`;
* the 23.1 simple lift (injectivity, `injOn_tipLog`);
* `η → 0` at `-∞`;
* strictly growing end times, so that the live set is open.
`exists_terminalIndex_ray` is the result: landing at a real `x` from the upper half plane gives
a terminal index. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace RayLog

theorem deck_zero (w : ℂ) : deck 0 w = w := by simp [deck]

/-- Consistency also matches the drivers of consecutive stages up to the earlier exit. -/
theorem stepU_of_consistent {W : ℕ → Window} {γ : Ray} (hc : Ray.consistent W γ) (n : ℕ)
    {r : ℝ} (hr : r ≤ (γ n).exitTime (W n)) : (γ (n + 1)).U r = (γ n).U r := by
  have hle := (step_of_consistent hc n).1
  obtain ⟨-, he⟩ := hc n
  have hU : (γ n).U r = (γ (n + 1)).U (min ((γ (n + 1)).exitTime (W n)) r) := by
    rw [← he]; rfl
  rw [hU, min_eq_right (hr.trans hle)]

theorem tipLog_agree {γ : Ray} {T : ℕ → ℝ} (hmono : Monotone T)
    (hU : ∀ n, ∀ r ≤ T n, (γ (n + 1)).U r = (γ n).U r)
    (hη : ∀ n, ∀ r ≤ T n, (γ (n + 1)).η r = (γ n).η r) {n i : ℕ} (hni : n ≤ i) {t : ℝ}
    (ht : t ≤ T n) : (γ i).tipLog t = (γ n).tipLog t := by
  apply N29_1.tipLog_congr
  · induction i, hni using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => rw [hU m t (ht.trans (hmono hnm)), ih]
  · show insert 0 ((γ i).η '' Iic t) = insert 0 ((γ n).η '' Iic t)
    congr 1
    apply image_congr
    intro s hs
    exact eta_agree_of_step hmono hη hni (le_trans hs ht)

/-- On a live stretch the log path is the stage `tipLog`. -/
theorem logPath_eq {V : Window} {γ : Ray} (hmono : Monotone (Ray.endTime V γ))
    (hU : ∀ n, ∀ r ≤ Ray.endTime V γ n, (γ (n + 1)).U r = (γ n).U r)
    (hη : ∀ n, ∀ r ≤ Ray.endTime V γ n, (γ (n + 1)).η r = (γ n).η r) {n : ℕ} {t : ℝ}
    (ht : t ≤ Ray.endTime V γ n) : Ray.logPath V γ t = (γ n).tipLog t := by
  have hmem : n ∈ {m | t ≤ Ray.endTime V γ m} := ht
  have h1 := Nat.sInf_le hmem
  have h2 : t ≤ Ray.endTime V γ (sInf {m | t ≤ Ray.endTime V γ m}) := Nat.sInf_mem ⟨n, hmem⟩
  show ((γ (sInf {m | t ≤ Ray.endTime V γ m})).absolute t).tipLog t = _
  rw [N29_1.tipLog_absolute le_rfl]
  exact (tipLog_agree hmono hU hη h1 h2).symm

/-- A stage `tipLog` is injective where the 23.1 simple lift exists. -/
theorem injOn_tipLog {e : PlaneRay} {T : ℝ} (hc : ContinuousOn e.tipLog (Iic T))
    (htip : ∀ t ≤ T, e.atTip t) (hne : ∀ t ≤ T, e.η t ≠ 0) (hl : e.simpleLiftTo T) :
    InjOn e.tipLog (Iic T) := by
  obtain ⟨l, hlc, hli, hle⟩ := hl
  let δ : ℝ → ℂ := fun u => e.tipLog u - l u
  have hδc : ContinuousOn δ (Iic T) := hc.sub hlc
  have hδint : ∀ u ∈ Iic T, ∃ n : ℤ, δ u = n * (2 * π * Complex.I) := fun u hu =>
    LiftInj.exists_int_of_exp_eq (N29_1.exp_tipLog (htip u hu) (hne u hu)) (hle u hu)
  have hδim : ∀ u ∈ Iic T, ∃ n : ℤ, (δ u).im = n * fullTurn := by
    intro u hu
    obtain ⟨n, hn⟩ := hδint u hu
    refine ⟨n, ?_⟩
    rw [hn, show ((n : ℂ) * (2 * π * Complex.I)) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_I_im, Complex.ofReal_re]
    rfl
  have hδre : ∀ u ∈ Iic T, (δ u).re = 0 := by
    intro u hu
    obtain ⟨n, hn⟩ := hδint u hu
    rw [hn, show ((n : ℂ) * (2 * π * Complex.I)) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hconst : ∀ u ∈ Iic T, ∀ w ∈ Iic T, δ u = δ w := by
    intro u hu w hw
    exact Complex.ext ((hδre u hu).trans (hδre w hw).symm)
      (N29_1.connected_turn_constant isPreconnected_Iic
        (Complex.continuous_im.comp_continuousOn hδc) hδim hu hw)
  intro s hs t ht hst
  apply hli hs ht
  have h := hconst s hs t ht
  have h1 : δ s = e.tipLog s - l s := rfl
  have h2 : δ t = e.tipLog t - l t := rfl
  rw [h1, h2, hst] at h
  linear_combination -h

/-- **e4 (a″).** The terminal index of `Passage.ray` from stage regularity. -/
theorem exists_terminalIndex_ray {U : Window} {z : ℂ} {γ : Ray} {k θ x : ℝ}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hU : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).U r = (γ n).U r)
    (hη : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r)
    (hgrow : ∀ n, ∃ m, Ray.endTime (around U z) γ n < Ray.endTime (around U z) γ m)
    (hc : ∀ n, ContinuousOn (γ n).tipLog (Iic (Ray.endTime (around U z) γ n)))
    (htip : ∀ n, ∀ t ≤ Ray.endTime (around U z) γ n, (γ n).atTip t)
    (hne : ∀ n, ∀ t ≤ Ray.endTime (around U z) γ n, (γ n).η t ≠ 0)
    (hl : ∀ n, (γ n).simpleLiftTo (Ray.endTime (around U z) γ n))
    (h0 : Tendsto (γ 0).η atBot (𝓝 0))
    (hH : ∀ᶠ u in late {t | Ray.live (around U z) γ t},
      (Passage.ray U z γ k θ).pos u ∈ IGBlueprint.H)
    (hxz : (x : ℂ) ≠ z)
    (hlim : Tendsto (Passage.ray U z γ k θ).pos (late {t | Ray.live (around U z) γ t})
      (𝓝 (x : ℂ))) :
    ∃ j : ℤ, (Passage.ray U z γ k θ).terminalIndex x j := by
  set V := around U z with hV
  set T := Ray.endTime V γ with hT
  let b := Passage.logLine V γ (.flow k 0 0) θ 0
  have hbI : b.I = {t | Ray.live V γ t} := rfl
  have hbpos : b.pos = deck 0 ∘ Ray.logPath V γ := rfl
  have hstage : ∀ n, ∀ t ≤ T n, b.pos t = (γ n).tipLog t := fun n t ht => by
    rw [hbpos, Function.comp_apply, deck_zero, logPath_eq hmono hU hη ht]
  have hlive : ∀ t, t ∈ b.I ↔ ∃ n, t ≤ T n := fun t => Iff.rfl
  have hIo : IsOpen b.I := by
    have : b.I = ⋃ m, Iio (T m) := by
      ext t
      rw [hlive, mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        obtain ⟨m, hm⟩ := hgrow n
        exact ⟨m, hn.trans_lt hm⟩
      · rintro ⟨m, hm⟩
        exact ⟨m, le_of_lt hm⟩
    rw [this]
    exact isOpen_iUnion fun m => isOpen_Iio
  have hIne : b.I.Nonempty := ⟨T 0, (hlive _).2 ⟨0, le_rfl⟩⟩
  have hId : ∀ t ∈ b.I, Iic t ⊆ b.I := fun t ht s hs => by
    obtain ⟨n, hn⟩ := (hlive t).1 ht
    exact (hlive s).2 ⟨n, (show s ≤ t from hs).trans hn⟩
  have hcont : ContinuousOn b.pos b.I := by
    intro t ht
    obtain ⟨n, hn⟩ := (hlive t).1 ht
    obtain ⟨m, hm⟩ := hgrow n
    have htm : t < T m := hn.trans_lt hm
    have hca : ContinuousAt (γ m).tipLog t := (hc m).continuousAt (Iic_mem_nhds htm)
    have heq : (γ m).tipLog =ᶠ[𝓝 t] b.pos := by
      filter_upwards [Iic_mem_nhds htm] with s hs
      exact (hstage m s hs).symm
    exact (hca.congr heq).continuousWithinAt
  have hinj : InjOn b.pos b.I := by
    intro s hs t ht hst
    obtain ⟨n₁, hn₁⟩ := (hlive s).1 hs
    obtain ⟨n₂, hn₂⟩ := (hlive t).1 ht
    set m := max n₁ n₂
    have hsm : s ≤ T m := hn₁.trans (hmono (le_max_left _ _))
    have htm : t ≤ T m := hn₂.trans (hmono (le_max_right _ _))
    rw [hstage m s hsm, hstage m t htm] at hst
    exact injOn_tipLog (hc m) (htip m) (hne m) (hl m) hsm htm hst
  have hlo : Tendsto (Complex.re ∘ b.pos) atBot atBot := by
    have hnorm : Tendsto (fun t => ‖(γ 0).η t‖) atBot (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := h0.norm
        rwa [norm_zero] at this
      · filter_upwards [eventually_le_atBot (T 0)] with t ht
        exact norm_pos_iff.2 (hne 0 t ht)
    refine (Real.tendsto_log_nhdsGT_zero.comp hnorm).congr' ?_
    filter_upwards [eventually_le_atBot (T 0)] with t ht
    rw [Function.comp_apply, Function.comp_apply, hstage 0 t ht,
      N29_1.re_tipLog (htip 0 t ht) (hne 0 t ht)]
  exact LiveSecants.exists_terminalIndex_project (b := b) hIo hIne hId hcont hinj hlo rfl hH hxz
    hlim

end RayLog

end IGBlueprint.Lib.N27_1
