import InteractingSLE.Spec.Sec5.Aux22StripHit
import InteractingSLE.Spec.Sec7.Lemma76EJunction
import InteractingSLE.Spec.Restart.RetEndLimit
import InteractingSLE.Spec.Sec2.MartingaleFinalFlow

/-!
# The bound given by the generating trace

If every point of `(0, y)` is swallowed while `y` is alive, then all these swallowing times are at most one finite time
`T`, and a point to the right of `y` is still alive at `T`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull)
open scoped NNReal ENNReal

/-! ### The bound given by the trace -/

lemma alive_congr' {w w' : ℝ → ℝ} {y t : ℝ} (h : ∀ r ∈ Icc (0 : ℝ) t, w r = w' r)
    (ha : Alive w y t) : Alive w' y t := by
  obtain ⟨X, hc, hX⟩ := ha
  exact ⟨X, hc, fun s hs => ⟨(hX s hs).1, by rw [← h s hs]; exact (hX s hs).2⟩⟩

/-- If every point of `(0, y)` is swallowed while `y` is alive, there is one finite time `T`, at most the lifetime,
which bounds all these swallowing times and at which a given point `v > y` is still alive. -/
theorem exists_trace_bound {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ} (hg : IsGeneratingTrace w ζ η)
    (hwc : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0)
    (htr : ζ = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop) {y v : ℝ} (hy : 0 < y) (hyv : y < v)
    (hit : ∀ x ∈ Ioo (0 : ℝ) y, ∃ s : ℝ≥0, (s : ℝ≥0∞) < ζ ∧
      Alive (fun u : ℝ => w u.toNNReal) y s ∧ ¬ Alive (fun u : ℝ => w u.toNNReal) x s) :
    ∃ T : ℝ≥0, (T : ℝ≥0∞) ≤ ζ ∧
      (∃ W' : ℝ → ℝ, Continuous W' ∧
        (∀ r : ℝ≥0, r ≤ T → (r : ℝ≥0∞) < ζ → W' r = w r) ∧ Alive W' v T) ∧
      ∀ x ∈ Ioo (0 : ℝ) y, ∀ τ : ℝ≥0,
        (∀ s : ℝ≥0, s < τ → Alive (fun u : ℝ => w u.toNNReal) x s) → τ ≤ T := by
  -- the frozen driver below the lifetime
  have hfro : ∀ t₂ : ℝ≥0, ∀ r : ℝ≥0, r ≤ t₂ →
      ∀ q ∈ Icc (0 : ℝ) r, frozenDrive w (t₂ : ℝ) q = w q.toNNReal := fun t₂ r hr q hq =>
    frozenDrive_eq ⟨hq.1, hq.2.trans (NNReal.coe_le_coe.2 hr)⟩
  have hbtw : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ → ∃ t₂ : ℝ≥0, s < t₂ ∧ ENNReal.ofReal (t₂ : ℝ) < ζ := by
    intro s hs
    obtain ⟨t₂, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
    exact ⟨t₂, ENNReal.coe_lt_coe.1 h1, by rw [ENNReal.ofReal_coe_nnreal]; exact h2⟩
  -- the first visit of `[x, ∞)`
  have hfirst : ∀ x ∈ Ioo (0 : ℝ) y, ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ∧
      (∃ r : ℝ, x ≤ r ∧ r < y ∧ η t = r) ∧ (∀ t' < t, ∀ r : ℝ, x ≤ r → η t' ≠ r) ∧
      ¬ Alive (fun u : ℝ => w u.toNNReal) x t := by
    intro x hx
    obtain ⟨s, hsζ, hay, hnx⟩ := hit x hx
    obtain ⟨t₂, hst₂, ht₂ζ⟩ := hbtw s hsζ
    have hvisit : ∃ t ≤ s, ∃ r : ℝ, x ≤ r ∧ η t = r := by
      by_contra hc
      push Not at hc
      have h := Sec7.Lemma76E.alive_of_trace_off hg hwc hw0 ht₂ζ (NNReal.coe_lt_coe.2 hst₂) hx.1
        (fun t ht r hr => hc t ht r hr)
      exact hnx (alive_congr' (hfro t₂ s hst₂.le) h)
    set S : Set ℝ≥0 := Icc 0 s ∩ η ⁻¹' (Complex.ofReal '' Ici x) with hS
    have hηc : ContinuousOn η (Icc 0 s) :=
      hg.2.1.mono fun q hq => (ENNReal.coe_le_coe.2 hq.2).trans hsζ.le
    have hScl : IsClosed S := hηc.preimage_isClosed_of_isClosed isClosed_Icc
      (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici)
    have hSne : S.Nonempty := by
      obtain ⟨t, ht, r, hr, he⟩ := hvisit
      exact ⟨t, ⟨zero_le, ht⟩, r, hr, he.symm⟩
    have hSbdd : BddBelow S := OrderBot.bddBelow S
    have htS : sInf S ∈ S := hScl.csInf_mem hSne hSbdd
    set t := sInf S with ht
    obtain ⟨htIcc, r, hr, hre⟩ := htS
    have hre' : η t = r := hre.symm
    have htζ : (t : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 htIcc.2) hsζ
    have hr0 : 0 < r := hx.1.trans_le hr
    have ht0 : 0 < t := by
      refine pos_iff_ne_zero.2 fun h => ?_
      rw [h, hg.1] at hre'
      exact hr0.ne (Complex.ofReal_eq_zero.1 hre'.symm).symm
    have htt₂ : t < t₂ := htIcc.2.trans_lt hst₂
    have hW : Continuous (frozenDrive w (t₂ : ℝ)) := continuous_frozenDrive_of_lt hwc ht₂ζ
    have hnr : ¬ Alive (frozenDrive w (t₂ : ℝ)) r t :=
      Sec7.Lemma76E.not_alive_of_visit hg hwc hw0 ht₂ζ ht0 (NNReal.coe_lt_coe.2 htt₂) hre'
    have hnx' : ¬ Alive (fun u : ℝ => w u.toNNReal) x t := fun h =>
      hnr ((alive_congr' (fun q hq => (hfro t₂ t htt₂.le q hq).symm) h).of_le hW hr t.coe_nonneg)
    have hry : r < y := by
      by_contra hc
      push Not at hc
      have h1 : Alive (frozenDrive w (t₂ : ℝ)) y t :=
        alive_congr' (fun q hq => (hfro t₂ t htt₂.le q hq).symm) (hay.mono (NNReal.coe_le_coe.2 htIcc.2))
      exact hnr (h1.of_le hW hc t.coe_nonneg)
    refine ⟨t, htζ, ⟨r, hr, hry, hre'⟩, fun t' ht' r' hr' he => ?_, hnx'⟩
    have : t' ∈ S := ⟨⟨zero_le, ht'.le.trans htIcc.2⟩, r', hr', he.symm⟩
    exact absurd (csInf_le hSbdd this) (not_le.2 ht')
  choose! tx htxζ htxr htxf htxn using hfirst
  -- the times are bounded
  have hbdd : BddAbove (tx '' Ioo (0 : ℝ) y) := by
    by_cases hζ : ζ = ⊤
    · obtain ⟨T0, hT0⟩ := eventually_atTop.1 ((htr hζ).eventually_ge_atTop y)
      refine ⟨T0, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, hry, he⟩ := htxr x hx
      by_contra hc
      have h := hT0 (tx x) (not_le.1 hc).le
      rw [he, Complex.norm_real, Real.norm_of_nonneg (hx.1.le.trans hr)] at h
      exact absurd h (not_le.2 hry)
    · refine ⟨ζ.toNNReal, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hζ]
      exact (htxζ x hx).le
  have hx0 : y / 2 ∈ Ioo (0 : ℝ) y := ⟨half_pos hy, half_lt_self hy⟩
  have hne : (tx '' Ioo (0 : ℝ) y).Nonempty := ⟨_, y / 2, hx0, rfl⟩
  set T := sSup (tx '' Ioo (0 : ℝ) y) with hT
  have hleT : ∀ x ∈ Ioo (0 : ℝ) y, tx x ≤ T := fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  have hTζ : (T : ℝ≥0∞) ≤ ζ := by
    by_cases hζ : ζ = ⊤
    · rw [hζ]; exact le_top
    · rw [← ENNReal.coe_toNNReal hζ, ENNReal.coe_le_coe]
      refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hζ]
      exact (htxζ x hx).le
  have hmono : ∀ x ∈ Ioo (0 : ℝ) y, ∀ x' ∈ Ioo (0 : ℝ) y, x ≤ x' → tx x ≤ tx x' := by
    intro x hx x' hx' h
    by_contra hc
    obtain ⟨r, hr, -, he⟩ := htxr x' hx'
    exact htxf x hx _ (not_le.1 hc) r (h.trans hr) he
  have hT0 : 0 < T := by
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h => ?_) (hleT _ hx0)
    obtain ⟨r, hr, -, he⟩ := htxr _ hx0
    rw [h, hg.1] at he
    exact (hx0.1.trans_le hr).ne (Complex.ofReal_eq_zero.1 he.symm).symm
  -- the trace at `T` is `y`
  have hηT : η T = y := by
    set xn : ℕ → ℝ := fun n => y - y / (n + 2) with hxn
    have hxnmem : ∀ n, xn n ∈ Ioo (0 : ℝ) y := by
      intro n
      have h1 : (0 : ℝ) < y / (n + 2) := by positivity
      have h2 : y / ((n : ℝ) + 2) < y := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg hy.le (Nat.cast_nonneg (α := ℝ) n)]
      constructor <;> simp only [hxn] <;> linarith
    have hxnm : Monotone xn := by
      intro a b hab
      have : y / ((b : ℝ) + 2) ≤ y / ((a : ℝ) + 2) :=
        div_le_div_of_nonneg_left hy.le (by positivity) (by
          have : (a : ℝ) ≤ b := by exact_mod_cast hab
          linarith)
      simp only [hxn]; linarith
    have hxnt : Tendsto xn atTop (𝓝 y) := by
      have h1 : Tendsto (fun n : ℕ => y / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop) y
      simpa [hxn] using (tendsto_const_nhds (x := y)).sub h1
    have htm : Monotone (fun n => tx (xn n)) := fun a b hab =>
      hmono _ (hxnmem a) _ (hxnmem b) (hxnm hab)
    have htb : BddAbove (range fun n => tx (xn n)) :=
      ⟨T, by rintro _ ⟨n, rfl⟩; exact hleT _ (hxnmem n)⟩
    have hsup : ⨆ n, tx (xn n) = T := by
      refine le_antisymm (ciSup_le fun n => hleT _ (hxnmem n)) (csSup_le hne ?_)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := (hxnt.eventually (lt_mem_nhds hx.2)).exists
      exact (hmono x hx _ (hxnmem n) hn.le).trans (le_ciSup htb n)
    have htt : Tendsto (fun n => tx (xn n)) atTop (𝓝 T) := hsup ▸ tendsto_atTop_ciSup htm htb
    have h1 : Tendsto (fun n => η (tx (xn n))) atTop (𝓝 (η T)) :=
      (hg.2.1 T hTζ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htt,
        Eventually.of_forall fun n => (htxζ _ (hxnmem n)).le⟩)
    have h2 : Tendsto (fun n => η (tx (xn n))) atTop (𝓝 (y : ℂ)) := by
      choose rn hr1 hr2 hr3 using fun n => htxr (xn n) (hxnmem n)
      have : Tendsto rn atTop (𝓝 y) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hxnt tendsto_const_nhds hr1 fun n => (hr2 n).le
      exact ((Complex.continuous_ofReal.tendsto y).comp this).congr fun n => (hr3 n).symm
    exact tendsto_nhds_unique h1 h2
  have hoff : ∀ s ≤ T, ∀ r : ℝ, v ≤ r → η s ≠ r := by
    intro s hs r hr he
    rcases hs.eq_or_lt with h | h
    · rw [h, hηT] at he
      have := Complex.ofReal_inj.1 he
      linarith
    · obtain ⟨_, ⟨x, hx, rfl⟩, hsx⟩ := exists_lt_of_lt_csSup hne h
      exact htxf x hx s hsx r ((hx.2.trans hyv).le.trans hr) he
  have hv : 0 < v := hy.trans hyv
  refine ⟨T, hTζ, ?_, fun x hx τ hτ => ?_⟩
  swap
  · refine le_trans (not_lt.1 fun hc => ?_) (hleT x hx)
    exact htxn x hx (hτ _ hc)
  rcases hTζ.lt_or_eq with hlt | heq
  · obtain ⟨t₂, hTt₂, ht₂ζ⟩ := hbtw T hlt
    refine ⟨frozenDrive w (t₂ : ℝ), continuous_frozenDrive_of_lt hwc ht₂ζ, fun r hr _ => ?_,
      Sec7.Lemma76E.alive_of_trace_off hg hwc hw0 ht₂ζ (NNReal.coe_lt_coe.2 hTt₂) hv hoff⟩
    rw [hfro t₂ r (hr.trans hTt₂.le) r ⟨r.coe_nonneg, le_rfl⟩, Real.toNNReal_coe]
  · have hg' : IsGeneratingTrace w (T : ℝ≥0∞) η := heq ▸ hg
    have hwT : ContinuousOn w {s | s < T} := hwc.mono fun s (hs : s < T) => heq ▸ ENNReal.coe_lt_coe.2 hs
    obtain ⟨c, hc⟩ := Restart.RetEnd.exists_tendsto_driver_of_isGeneratingTrace hg' (heq ▸ hwc) hw0 hT0
    set w'' : ℝ≥0 → ℝ := Sec7.RandRestart.extendAt w T c with hw''
    have hw''c : Continuous w'' := Sec7.RandRestart.continuous_extendAt hwT hc
    have hw''w : ∀ s : ℝ≥0, s < T → w'' s = w s := fun s hs => by
      simp [hw'', Sec7.RandRestart.extendAt, hs]
    set W' : ℝ → ℝ := fun s => w'' s.toNNReal with hW'
    have hW'c : Continuous W' := hw''c.comp continuous_real_toNNReal
    have hW'0 : W' 0 = 0 := by simp only [hW', Real.toNNReal_zero]; rw [hw''w 0 hT0, hw0]
    have hgen' : IsGeneratingTrace w'' T η :=
      Sec7.IsGeneratingTrace.congr_lt hg' fun t ht => hw''w t (ENNReal.coe_lt_coe.1 ht)
    have hIcc := Sec7.traceClosureStatement w'' T ⊤ ENNReal.coe_lt_top
      (hw''c.continuousOn) (by rw [hw''w 0 hT0, hw0]) η hgen'
    have hfill : IsFilling (fwdHull W' T) (η '' Icc 0 T) := hIcc.2.1
    have hηc : ContinuousOn η (Icc 0 T) :=
      hg'.2.1.mono fun q hq => ENNReal.coe_le_coe.2 hq.2
    set A := η '' Icc 0 T with hA
    have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hηc
    have hK : fwdHull W' T = fillH A := by
      have h := hfill
      rw [isFilling_iff_inter_H_eq_fillH hAc.isBounded hAc.isClosed,
        inter_eq_left.2 ((QuantumZipper.fwdHull_mono (W := W')).2 _)] at h
      exact h
    obtain ⟨R, hR⟩ := hAc.isBounded.subset_closedBall 0
    set e : ℝ := max R v + 1 with he
    have hve : v ≤ e := by rw [he]; linarith [le_max_right R v]
    have heR : R < |e| := by
      rw [abs_of_pos (by rw [he]; linarith [le_max_right R v])]
      rw [he]; linarith [le_max_left R v]
    obtain ⟨ρ, hρ, hball⟩ := Sec5.Aux22Strip.exists_ball_notMem_fillH_aux hAc hR (a := v) (b := e)
      (e := e) (x := v) (fun r hr ⟨s, hs, hγ⟩ => hoff s hs.2 r hr.1 hγ) ⟨le_rfl, hve⟩ ⟨hve, le_rfl⟩ heR
    obtain ⟨u, hu⟩ := ZhanGT4.exists_isForwardSol_of_disjoint_ball hW'c hW'0 hv.ne' T.coe_nonneg hρ (by
      rw [hK, Set.disjoint_left]
      exact fun z hz => hball z hz)
    refine ⟨W', hW'c, fun r _ hrζ => ?_,
      Sec7.Lemma76E.alive_of_isForwardSol hW'c T.coe_nonneg (by rw [hW'0]; exact hv) hu⟩
    have : r < T := by rw [← heq] at hrζ; exact ENNReal.coe_lt_coe.1 hrζ
    simp only [hW', Real.toNNReal_coe]
    exact hw''w r this

end IGBlueprint.Lib.BoundaryPoint.Many
