import IGBlueprint.Lib.N8_2FarPath
import IGBlueprint.Lib.N8_2FarUnique
import IGBlueprint.Lib.N6_1Input
import IGBlueprint.Lib.N8_2AgreeMeas

/-!
# Node 8.2, C1: the reference sample with the far image is a local `v`-solution (FarSetup, pathwise)

For `v = farLeft w x c` and a sample `a` of `w` (a generated stage whose drive solves the `w`
equations with seeds):

* `vpath_far`: while the driver stays right of `x`, the images of the marks of `v` along `a` solve
  the `v` equations driven by `btil` (Lib `N6_1Geom.geom_path`, then `N8_2FarPath.vpath_farLeft`,
  as Lib `N6_1Input.vpath_beyond`);
* `zpath_beyond`: if the driver stays right of `y ≥ x + d + 1` up to `t < life`, and the driving
  path `b'` equals `btil` whenever the driver stays right of `x + d` up to time at most `t + 1`,
  then the image path is a local `v`-solution driven by `b'` up to some horizon beyond `t`. The
  horizon comes from the continuity of the driver at `t`.

* `agreeWithin_far` (P): the tilted sample agrees with the reference sample within radius `R`
  (`N8_2Up.AgreeWithin`), from the splice before `T`, `zpath_beyond` and the hybrid uniqueness
  lemmas U1-U3 of `N8_2FarUnique`.

In FarSetup, `b'` is the Girsanov process: the cut drift equals the raw drift by
`N8_2FarDrift.drift_thDrift_eq_of_energy` + `farLeft_energy_le`, with gap `d` and time `t + 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2FarAgree

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow
open IGBlueprint.Lib.N6_1

variable {q : ℝ} {w : Word} {a : Stage}

/-- **The far word along the reference sample**, while the driver stays right of the far mark. -/
theorem vpath_far (hq : 0 < q) {x c : ℝ} (hvo : (N8_2Up.farLeft w x c).ordered) (hx0 : x ≤ 0)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) {b : ℝ≥0 → ℝ}
    (hpw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b
      a.life)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    {σ : ℝ≥0∞} (hσl : σ ≤ a.life) (hσ0 : 0 < σ)
    (hfar : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → x < a.realDriver t) :
    IsSLEPathUpTo q (N8_2Up.farLeft w x c).xL (N8_2Up.farLeft w x c).xR
      (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR a.W
      (imgL (N8_2Up.farLeft w x c) a.realDriver) (imgR (N8_2Up.farLeft w x c) a.realDriver)
      (btil q w (N8_2Up.farLeft w x c) a.realDriver b) σ :=
  N8_2FarPath.vpath_farLeft hq hvo hx0 hW hW0 (geom_path (hpw.isSLEPathUpTo hσl) hW hσ0)
    (fun s hs => hsR s (hs.trans_le hσl)) (fun s hs => hsL s (hs.trans_le hσl)) hfar

/-- **Beyond a window time, the far word along the reference sample is a local solution** driven
by any path that equals `btil` while the driver stays right of `x + d` up to time `t + 1`. -/
theorem zpath_beyond (hq : 0 < q) {x c d y : ℝ} (hvo : (N8_2Up.farLeft w x c).ordered)
    (hx0 : x ≤ 0) (hd : 0 < d) (hy : x + d + 1 ≤ y) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {b b' : ℝ≥0 → ℝ}
    (hpw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b
      a.life)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hWt : ∀ s ∈ Icc (0 : ℝ) t, y ≤ a.realDriver s)
    (hb' : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → (∀ u ∈ Icc (0 : ℝ) s, x + d ≤ a.realDriver u) →
      (s : ℝ) ≤ t + 1 → b' s = btil q w (N8_2Up.farLeft w x c) a.realDriver b s) :
    ∃ σ : ℝ≥0∞, (t : ℝ≥0∞) < σ ∧ σ ≤ a.life ∧
      IsSLEPathUpTo q (N8_2Up.farLeft w x c).xL (N8_2Up.farLeft w x c).xR
        (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR a.W
        (imgL (N8_2Up.farLeft w x c) a.realDriver) (imgR (N8_2Up.farLeft w x c) a.realDriver)
        b' σ := by
  have hg : Continuous a.realDriver := continuous_realDriver hW
  obtain ⟨δ₀, hδ₀, hδ⟩ :=
    Metric.continuousAt_iff.1 (hg.continuousAt : ContinuousAt a.realDriver (t : ℝ)) 1 one_pos
  have hm0 : 0 ≤ min δ₀ 1 := le_min hδ₀.le zero_le_one
  set δ : ℝ≥0 := (min δ₀ 1).toNNReal with hδdef
  have hδpos : 0 < (δ : ℝ) := by
    rw [hδdef, Real.coe_toNNReal _ hm0]; exact lt_min hδ₀ one_pos
  have hδle : (δ : ℝ) ≤ min δ₀ 1 := by rw [hδdef, Real.coe_toNNReal _ hm0]
  set σ : ℝ≥0∞ := min a.life ((t + δ : ℝ≥0) : ℝ≥0∞) with hσdef
  have hδpos' : (0 : ℝ≥0) < δ := by exact_mod_cast hδpos
  have htσ : (t : ℝ≥0∞) < σ :=
    lt_min ht (by exact_mod_cast lt_add_of_pos_right t hδpos')
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → (s : ℝ) < t + δ := fun s hs => by
    have h1 : (s : ℝ≥0∞) < ((t + δ : ℝ≥0) : ℝ≥0∞) := hs.trans_le (min_le_right _ _)
    exact_mod_cast h1
  -- the driver stays right of `x + d` before `σ`
  have hright : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → ∀ u ∈ Icc (0 : ℝ) s, x + d ≤ a.realDriver u := by
    intro s hs u hu
    have hs2 := hlt s hs
    rcases le_or_gt u t with hut | hut
    · linarith [hWt u ⟨hu.1, hut⟩]
    · have hdist : dist u (t : ℝ) < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hut)]
        linarith [hu.2, hδle, min_le_left δ₀ 1]
      have h1 := hδ hdist
      rw [Real.dist_eq] at h1
      have h2 := hWt t ⟨t.coe_nonneg, le_rfl⟩
      have h3 := (abs_lt.1 h1).1
      linarith
  have hσl : σ ≤ a.life := min_le_left _ _
  have hσ0 : 0 < σ := lt_of_le_of_lt bot_le htσ
  have hv := vpath_far (c := c) hq hvo hx0 hW hW0 hpw hsR hsL hσl hσ0
    fun s hs => by linarith [hright s hs s ⟨s.coe_nonneg, le_rfl⟩]
  refine ⟨σ, htσ, hσl, Assembly2.isSLEPathUpTo_congr hv rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun s hs => ?_⟩
  refine hb' s (hs.trans_le hσl) (hright s hs) ?_
  linarith [hlt s hs, hδle, min_le_right δ₀ 1]

/-- **One far sample up to the stop** (the analogue of Lib `N6_1Setup.sample_v`): before a time
`T` within the local stop of radius `r`, the driver stays right of `x + 2`. The stopped images of
`v` are a local solution driven by any path equal to `btil` before `T`, and the word seen from the
driver at `T` is good. -/
theorem sample_far (hq : 0 < q) {x c r : ℝ} (hvo : (N8_2Up.farLeft w x c).ordered)
    (hvr : ¬ ForceWord.ThresholdCondition (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR 0
      (N8_2Up.farLeft w x c).xL (N8_2Up.farLeft w x c).xR)
    (hx0 : x ≤ 0) (hxr : x + 2 ≤ -(r / 4))
    (hr : LocalExt.IsSeedRadius (N8_2Up.farLeft w x c).xL (N8_2Up.farLeft w x c).xR r)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) {b b' : ℝ≥0 → ℝ}
    (hpw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b
      a.life)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    {T : ℝ≥0} (hT0 : 0 < T) (hTl : (T : ℝ≥0∞) < a.life)
    (hTs : (T : WithTop ℝ≥0) ≤ LocalExt.localStopPath r a.life a.W)
    (hb' : ∀ t : ℝ≥0, t < T → b' t = btil q w (N8_2Up.farLeft w x c) a.realDriver b t) :
    (∀ s ∈ Icc (0 : ℝ) T, x + 2 ≤ a.realDriver s) ∧
      IsSLEPathUpTo q (N8_2Up.farLeft w x c).xL (N8_2Up.farLeft w x c).xR
        (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR (fun t => a.W (min t T))
        (fun i t => imgL (N8_2Up.farLeft w x c) a.realDriver i (min t T))
        (fun j t => imgR (N8_2Up.farLeft w x c) a.realDriver j (min t T)) b' T ∧
      Assembly2.GoodWord (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR
        ((fun i => imgL (N8_2Up.farLeft w x c) a.realDriver i T - a.W T),
          (fun j => imgR (N8_2Up.farLeft w x c) a.realDriver j T - a.W T)) := by
  have hWle : ∀ t : ℝ≥0, t ≤ T → |a.W t| ≤ r / 4 := fun t ht =>
    LocalExt.abs_le_of_le_localStopPath hW.continuousOn hW0 hr.1.le
      ((WithTop.coe_le_coe.2 ht).trans hTs) (lt_of_le_of_lt (by exact_mod_cast ht) hTl)
  have hright : ∀ s ∈ Icc (0 : ℝ) T, x + 2 ≤ a.realDriver s := fun s hs => by
    have h := hWle s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
    show x + 2 ≤ a.W s.toNNReal
    linarith [(abs_le.1 h).1]
  obtain ⟨σ, hTσ, -, hv⟩ := zpath_beyond (c := c) (d := 1)
    (b' := btil q w (N8_2Up.farLeft w x c) a.realDriver b) hq hvo hx0 one_pos
    (le_of_eq (by ring)) hW hW0 hpw hsR hsL hTl hright fun _ _ _ _ => rfl
  refine ⟨hright, path_in hTσ hv hb', ?_⟩
  exact goodWord_of_path hv hvo hvr hr hTσ (hWle T le_rfl) fun i j =>
    imgL_lt_imgR (continuous_realDriver hW) hvo hT0 i j

/-! ### Agreement within the window -/

/-- A closed condition holding before a positive time holds at it. -/
theorem mem_at_of_before {β : Type*} [TopologicalSpace β] {S : Set β} (hS : IsClosed S)
    {f : ℝ≥0 → β} (hf : Continuous f) {t : ℝ≥0} (ht0 : 0 < t) (h : ∀ s < t, f s ∈ S) :
    f t ∈ S := by
  have h1 : Iio t ⊆ f ⁻¹' S := fun s hs => h s (Set.mem_Iio.1 hs)
  have h2 := closure_minimal h1 (hS.preimage hf)
  rw [closure_Iio' (a := t) ⟨0, Set.mem_Iio.2 ht0⟩] at h2
  exact h2 (mem_Iic.2 le_rfl)

/-- Two continuous paths agreeing before a positive time agree at it. -/
theorem eq_at_of_before {β : Type*} [TopologicalSpace β] [T2Space β] {f g : ℝ≥0 → β}
    (hf : Continuous f) (hg : Continuous g) {t : ℝ≥0} (ht0 : 0 < t) (h : ∀ s < t, f s = g s) :
    f t = g t := by
  have h1 : Iio t ⊆ {s | f s = g s} := fun s hs => h s (Set.mem_Iio.1 hs)
  have h2 := closure_minimal h1 (isClosed_eq hf hg)
  rw [closure_Iio' (a := t) ⟨0, Set.mem_Iio.2 ht0⟩] at h2
  exact h2 (mem_Iic.2 le_rfl)

/-- **(P) The tilted sample agrees with the reference sample within radius `R`.**

`a` is the reference sample of `w` driven by `B`, `b` a sample of `v = farLeft w x c` driven by
`B'`, spliced from the images of `v` along `a` before `T` (`hag`). `B'` is `btil` while the driver
stays right of `x + d` up to time `Tmax` (`hB'`), and the driver stays right of `x + d + 1 ≤ -7R`
up to `T`. -/
theorem agreeWithin_far (hq : 0 < q) {x c d R : ℝ} {v : Word} (hv : v = N8_2Up.farLeft w x c)
    (hvo : v.ordered) (hvr : ¬ ForceWord.ThresholdCondition v.ρL v.ρR 0 v.xL v.xR)
    (hx0 : x ≤ 0) (hd : 0 < d) (hR : 0 < R) (hxR : x + d + 1 ≤ -(7 * R)) {b : Stage}
    (ha : a.generated) (haW : Continuous a.W) (haW0 : a.W 0 = 0) (haη : Continuous a.η)
    (haV : ∀ s i, Continuous (a.V s i)) {B B' : ℝ≥0 → ℝ}
    (hpw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) B
      a.life)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    (hb : b.generated) (hbW : Continuous b.W) (hbW0 : b.W 0 = 0) (hbη : Continuous b.η)
    (hbV : ∀ s i, Continuous (b.V s i))
    (hpv : IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR b.W (b.toDrive.left v) (b.toDrive.right v) B'
      b.life)
    {T : ℝ≥0} (hT0 : 0 < T) (hTl : (T : ℝ≥0∞) < a.life)
    (hWT : ∀ s ∈ Icc (0 : ℝ) T, x + d + 1 ≤ a.realDriver s)
    (hag : ∀ t < T, (t : ℝ≥0∞) < b.life → b.W t = a.W t ∧
      (∀ i, b.toDrive.left v i t = imgL v a.realDriver i t) ∧
      ∀ j, b.toDrive.right v j t = imgR v a.realDriver j t)
    {Tmax : ℝ} (hTm1 : (T : ℝ) + 1 ≤ Tmax) (hTm2 : R ^ 2 / 2 + 1 ≤ Tmax)
    (hB' : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → (∀ u ∈ Icc (0 : ℝ) s, x + d ≤ a.realDriver u) →
      (s : ℝ) ≤ Tmax → B' s = btil q w v a.realDriver B s) :
    N8_2Up.AgreeWithin w R a b := by
  subst hv
  have hg : Continuous a.realDriver := continuous_realDriver haW
  -- the image path of `v` beyond a window time
  have hZ : ∀ t₁ : ℝ≥0, (t₁ : ℝ≥0∞) < a.life →
      (∀ s ∈ Icc (0 : ℝ) t₁, x + d + 1 ≤ a.realDriver s) → (t₁ : ℝ) + 1 ≤ Tmax →
      ∃ σ : ℝ≥0∞, (t₁ : ℝ≥0∞) < σ ∧ σ ≤ a.life ∧
        IsSLEPathUpTo q (N8_2Up.farLeft w x c).xL (N8_2Up.farLeft w x c).xR
          (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR a.W
          (imgL (N8_2Up.farLeft w x c) a.realDriver) (imgR (N8_2Up.farLeft w x c) a.realDriver)
          B' σ :=
    fun t₁ ht₁ hW₁ hm => zpath_beyond hq hvo hx0 hd le_rfl haW haW0 hpw hsR hsL ht₁ hW₁
      fun s hs hs' hsm => hB' s hs hs' (hsm.trans hm)
  -- the tilted sample lives past `T`
  obtain ⟨σT, hTσT, -, hzT⟩ := hZ T hTl hWT hTm1
  have hlifeT : (T : ℝ≥0∞) < b.life := by
    by_contra hle
    have hle' := not_lt.1 hle
    obtain ⟨σ0, hσ0e⟩ : ∃ σ0 : ℝ≥0, (σ0 : ℝ≥0∞) = b.life :=
      ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle')⟩
    have hσ0T : σ0 ≤ T := by rw [← hσ0e] at hle'; exact_mod_cast hle'
    have hσ0pos : 0 < σ0 := by
      rcases eq_zero_or_pos σ0 with h0 | h0
      · exfalso
        have hz : b.life = 0 := by rw [← hσ0e, h0, ENNReal.coe_zero]
        exact hvr (hpv.isForcePath.threshold_of_eq_zero hz)
      · exact h0
    refine N8_2FarUnique.not_lifetime_eq hpv hzT hσ0pos hσ0e
      (lt_of_le_of_lt (by exact_mod_cast hσ0T) hTσT) fun t ht => ?_
    exact hag t (lt_of_lt_of_le ht hσ0T) (by rw [← hσ0e]; exact_mod_cast ht)
  have hagT : ∀ t < T, b.W t = a.W t ∧
      (∀ i, b.toDrive.left (N8_2Up.farLeft w x c) i t =
        imgL (N8_2Up.farLeft w x c) a.realDriver i t) ∧
      ∀ j, b.toDrive.right (N8_2Up.farLeft w x c) j t =
        imgR (N8_2Up.farLeft w x c) a.realDriver j t :=
    fun t ht => hag t ht (lt_trans (by exact_mod_cast ht) hlifeT)
  have hsepT : ∀ i j, b.toDrive.left (N8_2Up.farLeft w x c) i T <
      b.toDrive.right (N8_2Up.farLeft w x c) j T := hpv.vL_lt_vR_of_pos hvo hT0 hlifeT
  -- (U1) agreement before both horizons
  have hU1 : ∀ σ : ℝ≥0∞, (T : ℝ≥0∞) < σ →
      IsSLEPathUpTo q (N8_2Up.farLeft w x c).xL (N8_2Up.farLeft w x c).xR
        (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR a.W
        (imgL (N8_2Up.farLeft w x c) a.realDriver) (imgR (N8_2Up.farLeft w x c) a.realDriver)
        B' σ → ∀ t : ℝ≥0, (t : ℝ≥0∞) < min b.life σ → b.W t = a.W t ∧
      (∀ i, b.toDrive.left (N8_2Up.farLeft w x c) i t =
        imgL (N8_2Up.farLeft w x c) a.realDriver i t) ∧
      ∀ j, b.toDrive.right (N8_2Up.farLeft w x c) j t =
        imgR (N8_2Up.farLeft w x c) a.realDriver j t :=
    fun σ hTσ hz t ht => N8_2FarUnique.agree_of_agree_before (hpv.isSLEPathUpTo le_rfl) hz hT0
      hlifeT hTσ hagT hsepT ht
  -- (U2) the tilted sample outlives every horizon of the image path past `T`
  have hU2 : ∀ σ : ℝ≥0∞, (T : ℝ≥0∞) < σ →
      IsSLEPathUpTo q (N8_2Up.farLeft w x c).xL (N8_2Up.farLeft w x c).xR
        (N8_2Up.farLeft w x c).ρL (N8_2Up.farLeft w x c).ρR a.W
        (imgL (N8_2Up.farLeft w x c) a.realDriver) (imgR (N8_2Up.farLeft w x c) a.realDriver)
        B' σ → σ ≤ b.life := by
    intro σ hTσ hz
    by_contra hlt
    have hlt' := not_le.1 hlt
    obtain ⟨σ1, hσ1e⟩ : ∃ σ1 : ℝ≥0, (σ1 : ℝ≥0∞) = b.life :=
      ⟨_, ENNReal.coe_toNNReal (ne_top_of_lt hlt')⟩
    have hTσ1 : T < σ1 := by
      have h := hlifeT
      rw [← hσ1e] at h
      exact_mod_cast h
    have hσ1σ : (σ1 : ℝ≥0∞) < σ := by rw [hσ1e]; exact hlt'
    refine N8_2FarUnique.not_lifetime_eq hpv hz (hT0.trans hTσ1) hσ1e hσ1σ fun t ht => ?_
    have ht1 : (t : ℝ≥0∞) < σ1 := by exact_mod_cast ht
    exact hU1 σ hTσ hz t (lt_min (by rw [← hσ1e]; exact ht1) (ht1.trans hσ1σ))
  -- the reference marks of `w` are images
  have hpwu := hpw.isSLEPathUpTo (le_refl a.life)
  have hVw : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      (∀ i, a.toDrive.left w i t = imgL w a.realDriver i t) ∧
      ∀ j, a.toDrive.right w j t = imgR w a.realDriver j t :=
    fun t ht => ⟨fun i => path_imgL hpwu haW ht i, fun j => path_imgR hpwu haW ht j⟩
  -- the marks of `w` read the same in both samples
  have hV : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      (∀ i, b.toDrive.left (N8_2Up.farLeft w x c) i t =
        imgL (N8_2Up.farLeft w x c) a.realDriver i t) →
      (∀ j, b.toDrive.right (N8_2Up.farLeft w x c) j t =
        imgR (N8_2Up.farLeft w x c) a.realDriver j t) →
      ∀ s i, i < (w.atSide s).length → b.V s i t = a.V s i t := by
    intro t ht hLt hRt s i hi
    obtain ⟨hLw, hRw⟩ := hVw t ht
    cases s with
    | left =>
      have hi0 : i < w.left.length := hi
      have hi' : i < (N8_2Up.farLeft w x c).left.length := by
        show i < (w.left ++ [(x, c)]).length
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_succ_of_lt hi0
      have ex : (N8_2Up.farLeft w x c).xL ⟨i, hi'⟩ = w.xL ⟨i, hi0⟩ := by
        show ((w.left ++ [(x, c)]).get ⟨i, hi'⟩).1 = (w.left.get ⟨i, hi0⟩).1
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_left hi0]
      have e1 := hLt ⟨i, hi'⟩
      have e2 := hLw ⟨i, hi0⟩
      show b.toDrive.left (N8_2Up.farLeft w x c) ⟨i, hi'⟩ t = a.toDrive.left w ⟨i, hi0⟩ t
      rw [e1, e2]
      show limg a.realDriver ((N8_2Up.farLeft w x c).xL ⟨i, hi'⟩) t =
        limg a.realDriver (w.xL ⟨i, hi0⟩) t
      rw [ex]
    | right =>
      have hi0 : i < w.right.length := hi
      have e1 := hRt ⟨i, hi0⟩
      have e2 := hRw ⟨i, hi0⟩
      show b.toDrive.right (N8_2Up.farLeft w x c) ⟨i, hi0⟩ t = a.toDrive.right w ⟨i, hi0⟩ t
      rw [e1, e2]
      rfl
  intro t htl hwin
  -- the window bounds strictly before the lifetime
  have hwinA : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → s ≤ t →
      2 * (s : ℝ) ≤ R ^ 2 ∧ ∀ u ∈ Icc (0 : ℝ) s, |a.realDriver u| ≤ 7 * R :=
    fun s hs hst => N8_2FarPath.window_bounds ha hg (realDriver_zero haW0) hs hR
      fun u hu => hwin u (hu.trans hst)
  -- agreement at every window time before the lifetime
  have hagS : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → s ≤ t → (s : ℝ≥0∞) < b.life ∧ b.W s = a.W s ∧
      (∀ i, b.toDrive.left (N8_2Up.farLeft w x c) i s =
        imgL (N8_2Up.farLeft w x c) a.realDriver i s) ∧
      ∀ j, b.toDrive.right (N8_2Up.farLeft w x c) j s =
        imgR (N8_2Up.farLeft w x c) a.realDriver j s := by
    intro s hs hst
    rcases lt_or_ge s T with hsT | hsT
    · have hsb : (s : ℝ≥0∞) < b.life := lt_trans (by exact_mod_cast hsT) hlifeT
      exact ⟨hsb, hag s hsT hsb⟩
    · obtain ⟨h2s, hWs⟩ := hwinA s hs hst
      have hW₁ : ∀ u ∈ Icc (0 : ℝ) s, x + d + 1 ≤ a.realDriver u := fun u hu => by
        linarith [(abs_le.1 (hWs u hu)).1]
      obtain ⟨σ, hsσ, -, hz⟩ := hZ s hs hW₁ (by linarith)
      have hTσ : (T : ℝ≥0∞) < σ := lt_of_le_of_lt (by exact_mod_cast hsT) hsσ
      have hsb : (s : ℝ≥0∞) < b.life := lt_of_lt_of_le hsσ (hU2 σ hTσ hz)
      exact ⟨hsb, hU1 σ hTσ hz s (lt_min hsb hsσ)⟩
  rcases htl.lt_or_eq with htlt | hteq
  · -- a window time before the lifetime
    obtain ⟨hsb, hWs, hLs, hRs⟩ := hagS t htlt le_rfl
    refine ⟨hsb.le, ?_, hWs, hV t htlt hLs hRs, fun h => absurd h htlt.ne⟩
    exact N8_2AgreeMeas.eta_eq_of_W_eq ha hb haW hbW haW0 hbW0 htlt hsb fun r hr =>
      (hagS r (lt_of_le_of_lt (by exact_mod_cast hr) htlt) hr).2.1
  · -- the lifetime is a window time
    have hTt : T < t := by
      have h := hTl
      rw [← hteq] at h
      exact_mod_cast h
    have ht0 : 0 < t := hT0.trans hTt
    have hlt : ∀ s < t, (s : ℝ≥0∞) < a.life := fun s hs => by rw [← hteq]; exact_mod_cast hs
    have hbef := fun s (hs : s < t) => hagS s (hlt s hs) hs.le
    -- the tilted sample lives at least as long
    have hbt : (t : ℝ≥0∞) ≤ b.life := by
      by_contra hlt'
      have hlt'' := not_le.1 hlt'
      obtain ⟨σ1, hσ1e⟩ : ∃ σ1 : ℝ≥0, (σ1 : ℝ≥0∞) = b.life :=
        ⟨_, ENNReal.coe_toNNReal (ne_top_of_lt hlt'')⟩
      have hσ1t : σ1 < t := by rw [← hσ1e] at hlt''; exact_mod_cast hlt''
      have h1 := (hbef σ1 hσ1t).1
      rw [hσ1e] at h1
      exact lt_irrefl _ h1
    -- and no longer: the reference sample dies at a threshold state, which the far mark does not
    -- change
    have hbt' : b.life ≤ (t : ℝ≥0∞) := by
      by_contra hlt'
      have htb := not_le.1 hlt'
      have hthrw : ForceWord.ThresholdCondition w.ρL w.ρR (a.W t)
          (fun i => imgL w a.realDriver i t) (fun j => imgR w a.realDriver j t) := by
        refine hpw.isForcePath.threshold_of_tendsto ht0 hteq ?_
        have hcont : ContinuousAt (fun s : ℝ≥0 => (a.W s, fun i => imgL w a.realDriver i s,
            fun j => imgR w a.realDriver j s)) t :=
          haW.continuousAt.prodMk ((continuousAt_pi.2 fun i =>
            (isForcePath_limg hg (w.xL i)).1.continuousAt).prodMk
            (continuousAt_pi.2 fun j => (isForcePath_rightImg hg (w.xR j)).1.continuousAt))
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        obtain ⟨e1, e2⟩ := hVw s (hlt s hs)
        simp only [e1, e2]
      -- the driver at the lifetime is right of the far mark
      have hgt : x + d + 1 ≤ a.realDriver t := by
        have := mem_at_of_before (S := Ici (x + d + 1)) isClosed_Ici
          (hg.comp NNReal.continuous_coe) ht0 fun s hs => by
            have h7 := (hwinA s (hlt s hs) hs.le).2 s ⟨s.coe_nonneg, le_rfl⟩
            show x + d + 1 ≤ a.realDriver s
            linarith [(abs_le.1 h7).1]
        exact this
      have hlx : limg a.realDriver x t ≤ x := by
        have := mem_at_of_before (S := Iic x) isClosed_Iic (isForcePath_limg hg x).1 ht0
          fun s hs => by
            show limg a.realDriver x s ≤ x
            exact N8_2FarPath.limg_le_start hg (realDriver_zero haW0) hx0 fun u hu =>
              hsL u (lt_of_le_of_lt (by exact_mod_cast hu) (hlt s hs))
        exact this
      have hx : limg a.realDriver x t ≠ a.realDriver t := by
        intro h; linarith
      have hthrv := (N8_2FarPath.thr_farLeft_iff w x c a.realDriver t hx).2
        (by rw [realDriver_coe]; exact hthrw)
      rw [realDriver_coe] at hthrv
      refine N8_2FarUnique.not_threshold_of_agree (w' := a.W)
        (vL' := imgL (N8_2Up.farLeft w x c) a.realDriver)
        (vR' := imgR (N8_2Up.farLeft w x c) a.realDriver) hpv ht0 htb haW.continuousOn
        (fun i => (isForcePath_limg hg ((N8_2Up.farLeft w x c).xL i)).1.continuousOn)
        (fun j => (isForcePath_rightImg hg ((N8_2Up.farLeft w x c).xR j)).1.continuousOn)
        (fun s hs => (hbef s hs).2) hthrv
    have hbl : b.life = a.life := (le_antisymm hbt' hbt).trans hteq
    refine ⟨hbt, ?_, ?_, ?_, fun _ => hbl⟩
    · exact eq_at_of_before hbη haη ht0 fun s hs =>
        N8_2AgreeMeas.eta_eq_of_W_eq ha hb haW hbW haW0 hbW0 (hlt s hs) (hbef s hs).1
          fun r hr => (hbef r (lt_of_le_of_lt hr hs)).2.1
    · exact eq_at_of_before hbW haW ht0 fun s hs => (hbef s hs).2.1
    · intro side i hi
      exact eq_at_of_before (hbV side i) (haV side i) ht0 fun s hs =>
        hV s (hlt s hs) (hbef s hs).2.2.1 (hbef s hs).2.2.2 side i hi

end IGBlueprint.Lib.N8_2FarAgree
