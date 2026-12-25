import IGBlueprint.Lib.PrintedP5Collar
import IGBlueprint.Lib.N29_12FinArc
import IGBlueprint.Lib.N30_2FinPairNear

/-!
# IG IV, Theorem 1.7: two means which agree at the inner points of the arcs agree near the set

`K` is a compact set and finitely many curves `α i`, stopped at `T i`, reach its boundary up to finitely many
exceptional accesses. Suppose that the difference of two means off `K` tends to the constant `k` in every conformal
half disk whose diameter lies in a simple arc of one of the curves. Then in every component of the complement the
difference is close to `k` near all of `K` (`near_set`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc arc arc_eq)
open IGBlueprint.Lib.N29_12Fin (arc_moves part_arc)
open IGBlueprint.Lib.N30_2Fin (ArcVanish HD.sub HD.value HD.value_sub HD.value_shift chartBound_of near_all
  exists_smooth_window)

local notation "I" => unitInterval

/-! ## Parts of a stopped curve -/

/-- The inner points of an arc of a function which is locally simple. -/
theorem openTrace_arc {α : ℝ → ℂ} {A B : ℝ} (hAB : A < B) (hc : ContinuousOn α (Icc A B))
    (hl : ∀ q ∈ Ioo A B, LocArc α q) : pt ⁻¹' (arc α A B).openTrace = α '' Ioo A B := by
  obtain ⟨E, hE, -, h0, h1, hr⟩ := N30_1RawClock.exists_raw_clock (arc_moves hAB hc hl)
  rw [← arc_eq hAB.le hc] at hr
  have hr' : ∀ q : I, (arc α A B).run (E q) = pt (α (A + (B - A) * (q : ℝ))) := hr
  have hBA : 0 < B - A := sub_pos.2 hAB
  ext z
  constructor
  · rintro ⟨x, hx, hxz⟩
    obtain ⟨q, hq⟩ := E.surjective ⟨x, Ioo_subset_Icc_self hx⟩
    have hqx : ((E q : I) : ℝ) = x := congrArg Subtype.val hq
    have q0 : (0 : I) < q := by
      refine hE.lt_iff_lt.1 ?_
      rw [h0, hq]
      exact Subtype.mk_lt_mk.2 hx.1
    have q1 : q < (1 : I) := by
      refine hE.lt_iff_lt.1 ?_
      rw [h1, hq]
      exact Subtype.mk_lt_mk.2 hx.2
    have q0' : (0 : ℝ) < q := q0
    have q1' : (q : ℝ) < 1 := q1
    have e : pt (α (A + (B - A) * (q : ℝ))) = pt z := by
      rw [← hr' q, hqx]
      exact hxz
    exact ⟨_, ⟨by nlinarith, by nlinarith⟩, OnePoint.coe_injective e⟩
  · rintro ⟨t, ht, rfl⟩
    have t0 : 0 < (t - A) / (B - A) := div_pos (sub_pos.2 ht.1) hBA
    have t1 : (t - A) / (B - A) < 1 := (div_lt_one hBA).2 (by linarith [ht.2])
    let q : I := ⟨(t - A) / (B - A), t0.le, t1.le⟩
    have q0 : (0 : I) < q := Subtype.mk_lt_mk.2 t0
    have q1 : q < (1 : I) := Subtype.mk_lt_mk.2 t1
    have e0 : E 0 < E q := hE q0
    have e1 : E q < E 1 := hE q1
    rw [h0] at e0
    rw [h1] at e1
    refine ⟨((E q : I) : ℝ), ⟨e0, e1⟩, ?_⟩
    rw [hr' q]
    show pt (α (A + (B - A) * ((t - A) / (B - A)))) = pt (α t)
    rw [mul_div_cancel₀ _ hBA.ne', add_sub_cancel]

theorem locArc_scale {α : ℝ → ℂ} {T q : ℝ} (hT : 0 < T) (h : LocArc α (T * q)) :
    LocArc (fun x => α (T * x)) q := by
  obtain ⟨d, hd, hc, hi⟩ := h
  have hm : MapsTo (fun x => T * x) (Icc (q - d / T) (q + d / T)) (Icc (T * q - d) (T * q + d)) := fun x hx => by
    have e : T * (d / T) = d := mul_div_cancel₀ _ hT.ne'
    have h1 := mul_le_mul_of_nonneg_left hx.1 hT.le
    have h2 := mul_le_mul_of_nonneg_left hx.2 hT.le
    rw [mul_sub, e] at h1
    rw [mul_add, e] at h2
    exact ⟨h1, h2⟩
  exact ⟨d / T, div_pos hd hT, hc.comp (continuous_const.mul continuous_id).continuousOn hm,
    hi.comp (mul_right_injective₀ hT.ne').injOn hm⟩

/-- The inner points of a part of a stopped curve are the points of the function at the times between. -/
theorem openTrace_part {α : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hc : Continuous α) (hl : ∀ t > 0, LocArc α t) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ∃ A B : ℝ, 0 ≤ A ∧ A < B ∧ B ≤ T ∧ pt ⁻¹' ((arc α 0 T).part s t).openTrace = α '' Ioo A B := by
  set β : ℝ → ℂ := fun x => α (T * x) with hβ
  have hβc : Continuous β := hc.comp (continuous_const.mul continuous_id)
  have hβl : ∀ q > 0, LocArc β q := fun q hq => locArc_scale hT (hl _ (mul_pos hT hq))
  have e1 : arc α 0 T = arc β 0 1 := by
    refine N17_2Chart.ofFun_congr fun q => ?_
    show pt (α (0 + (T - 0) * (q : ℝ))) = pt (α (T * (0 + (1 - 0) * (q : ℝ))))
    congr 2
    ring
  obtain ⟨E, hE⟩ := part_arc hβc.continuousOn fun q hq => hβl q hq.1
  let s' : I := ⟨s, hs, hst.le.trans ht⟩
  let t' : I := ⟨t, hs.trans hst.le, ht⟩
  have hs't' : s' < t' := Subtype.mk_lt_mk.2 hst
  set a := E.symm s' with ha
  set b := E.symm t' with hb
  have hab : a < b := E.symm.strictMono hs't'
  have hab' : (a : ℝ) < b := hab
  have e2 : (arc β 0 1).part s t = arc β a b := by
    have h := hE a b hab.le
    rw [ha, hb, E.apply_symm_apply, E.apply_symm_apply] at h
    exact h
  have a0 : (0 : ℝ) ≤ a := a.2.1
  have b1 : (b : ℝ) ≤ 1 := b.2.2
  refine ⟨T * a, T * b, mul_nonneg hT.le a0, mul_lt_mul_of_pos_left hab' hT, by nlinarith, ?_⟩
  rw [e1, e2, openTrace_arc hab' hβc.continuousOn fun q hq => hβl q (a0.trans_lt hq.1)]
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨T * q, ⟨mul_lt_mul_of_pos_left hq.1 hT, mul_lt_mul_of_pos_left hq.2 hT⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q / T, ⟨(lt_div_iff₀ hT).2 (by linarith [hq.1]), (div_lt_iff₀ hT).2 (by linarith [hq.2])⟩, ?_⟩
    show α (T * (q / T)) = α q
    rw [mul_div_cancel₀ _ hT.ne']

/-- A short piece of a straightened line lies in a given simple arc of the curve round its centre. -/
theorem exists_small_piece {G : ℂ ≃ₜ ℂ} {α : ℝ → ℂ} {t e : ℝ} (he : 0 < e)
    (hc : ContinuousOn α (Icc (t - e) (t + e))) (hi : InjOn α (Icc (t - e) (t + e))) (h0 : G 0 = α t)
    (hsub : α '' Icc (t - e) (t + e) ⊆ G '' (Complex.ofReal '' Ioo (-1) 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ G '' (Complex.ofReal '' Ioo (-δ) δ) ⊆ α '' Ioo (t - e) (t + e) := by
  set ρ : ℝ → ℝ := fun x => (G.symm (α x)).re with hρ
  have hre : ∀ x ∈ Icc (t - e) (t + e), G (ρ x : ℂ) = α x := fun x hx => by
    obtain ⟨_, ⟨y, -, rfl⟩, hy⟩ := hsub (mem_image_of_mem α hx)
    have h1 : G.symm (α x) = (y : ℂ) := by rw [← hy, G.symm_apply_apply]
    show G (((G.symm (α x)).re : ℝ) : ℂ) = α x
    rw [h1, Complex.ofReal_re, hy]
  have hρc : ContinuousOn ρ (Icc (t - e) (t + e)) :=
    Complex.continuous_re.comp_continuousOn (G.symm.continuous.comp_continuousOn hc)
  have hρi : InjOn ρ (Icc (t - e) (t + e)) := fun x hx y hy h =>
    hi hx hy (by rw [← hre x hx, ← hre y hy, h])
  have hle : t - e ≤ t + e := by linarith
  have ml : t - e ∈ Icc (t - e) (t + e) := left_mem_Icc.2 hle
  have mr : t + e ∈ Icc (t - e) (t + e) := right_mem_Icc.2 hle
  have mt : t ∈ Icc (t - e) (t + e) := ⟨by linarith, by linarith⟩
  have ρt : ρ t = 0 := by
    show (G.symm (α t)).re = 0
    rw [← h0, G.symm_apply_apply, Complex.zero_re]
  obtain ⟨l, r, hl, hr, hlr⟩ : ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ Ioo l r ⊆ ρ '' Ioo (t - e) (t + e) := by
    rcases hρc.strictMonoOn_of_injOn_Icc' hle hρi with hm | hm
    · refine ⟨ρ (t - e), ρ (t + e), ?_, ?_, intermediate_value_Ioo hle hρc⟩
      · rw [← ρt]; exact hm ml mt (by linarith)
      · rw [← ρt]; exact hm mt mr (by linarith)
    · refine ⟨ρ (t + e), ρ (t - e), ?_, ?_, intermediate_value_Ioo' hle hρc⟩
      · rw [← ρt]; exact hm mt mr (by linarith)
      · rw [← ρt]; exact hm ml mt (by linarith)
  have hδ : 0 < min 1 (min (-l) r) := lt_min one_pos (lt_min (neg_pos.2 hl) hr)
  refine ⟨min 1 (min (-l) r), hδ, min_le_left _ _, ?_⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have m1 : min 1 (min (-l) r) ≤ -l := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : min 1 (min (-l) r) ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hyl : y ∈ Ioo l r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨x, hx, hxy⟩ := hlr hyl
  refine ⟨x, hx, ?_⟩
  rw [← hxy, hre x (Ioo_subset_Icc_self hx)]

/-! ## From conformal half disks to the banks of the curves -/

/-- A function which tends to zero in every conformal half disk with diameter in a simple arc vanishes at the banks. -/
theorem arcVanish_of_charts {m : ℕ} {α : Fin m → ℝ → ℂ} {T : Fin m → ℝ} {B : Set ℂ} {Q : ℂ → ℝ}
    (hT : ∀ i, 0 < T i) (hc : ∀ i, Continuous (α i)) (hl : ∀ i, ∀ t > 0, LocArc (α i) t)
    (h : ∀ i s r, 0 < s → s < r → r ≤ T i → InjOn (α i) (Icc s r) → ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
      (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ α i '' Ioo s r) → MapsTo f (halfDisk R) B →
        Tendsto (fun z => Q (f z)) (𝓝[IGBlueprint.H] 0) (𝓝 0)) :
    ArcVanish (fun i => arc (α i) 0 (T i)) B Q := by
  intro i F s t hs hst ht hF hS
  obtain ⟨A, A', hA, hAA', hA'T, hpart⟩ := openTrace_part (hT i) (hc i) (hl i) hs hst ht
  have hF' : F '' (Complex.ofReal '' Ioo (-1) 1) = α i '' Ioo A A' := hF.trans hpart
  have h0F : F 0 ∈ F '' (Complex.ofReal '' Ioo (-1) 1) :=
    ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, Complex.ofReal_zero⟩, rfl⟩
  rw [hF'] at h0F
  obtain ⟨q, hq, hq0⟩ := h0F
  obtain ⟨d, hd, -, hdi⟩ := hl i q (hA.trans_lt hq.1)
  have hm : 0 < min d (min (q - A) (A' - q)) := lt_min hd (lt_min (sub_pos.2 hq.1) (sub_pos.2 hq.2))
  set e := min d (min (q - A) (A' - q)) / 2 with he
  have he0 : 0 < e := half_pos hm
  have e1 : e ≤ d := (half_le_self hm.le).trans (min_le_left _ _)
  have e2 : e < q - A := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : e < A' - q := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hinj : InjOn (α i) (Icc (q - e) (q + e)) := hdi.mono (Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨δ, hδ, hδ1, hδs⟩ := exists_small_piece (G := F) he0 (hc i).continuousOn hinj hq0.symm (by
    rw [hF']
    exact image_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨f, R, hf, h1, h2, h3⟩ := exists_bank_chart F hδ
  have hin : F '' (ball 0 δ ∩ {w : ℂ | 0 < w.im}) ⊆ F '' (IGBlueprint.H ∩ D) :=
    image_mono fun w hw => ⟨hw.2, ball_subset_ball hδ1 hw.1⟩
  have h4 := h i (q - e) (q + e) (by linarith) (by linarith) (by linarith) hinj f R hf
    (fun y hy => hδs (h1 y hy)) (h2.mono_right (hin.trans hS))
  refine (tendsto_map'_iff.2 h4).mono_left (le_trans ?_ h3)
  refine nhdsWithin_le_iff.2 ?_
  refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (F.isOpenMap.image_mem_nhds (ball_mem_nhds (0 : ℂ) hδ)))) ?_
  rintro _ ⟨⟨u, hu, rfl⟩, v, hv, hvu⟩
  obtain rfl := F.injective hvu
  exact ⟨v, ⟨hv, hu.1⟩, rfl⟩

/-! ## Near the whole set -/

/-- **Two means which differ by `k` at the inner points of the arcs differ by almost `k` near the set.** -/
theorem near_set {U : Window} {K : Set ℂ} {m : ℕ} {α : Fin m → ℝ → ℂ} {T : Fin m → ℝ} {M M' : Fld U} {k : ℝ}
    (hUc : IsConnected (points U)) (hK : IsCompact K) (hKU : K ⊆ points U)
    (hM : HarmonicDist M (points U \ K)) (hM' : HarmonicDist M' (points U \ K))
    (hlog : ∀ L ⊆ points U, IsCompact L → ∀ g r, bankChart (points U \ K) r g → MapsTo g (halfDisk r) L →
      chartBound (hvalue M ∘ g) r)
    (hlog' : ∀ L ⊆ points U, IsCompact L → ∀ g r, bankChart (points U \ K) r g → MapsTo g (halfDisk r) L →
      chartBound (hvalue M' ∘ g) r)
    (hT : ∀ i, 0 < T i) (hc : ∀ i, Continuous (α i)) (hl : ∀ i, ∀ t > 0, LocArc (α i) t)
    (hfin : ∀ V : Window, smoothBoundary V → insideCompactly V U → K ⊆ points V →
      ∀ A, IsComp (points V \ K) A → finiteExceptions (fun i => arc (α i) 0 (T i)) V A)
    (hlim : ∀ i s r, 0 < s → s < r → r ≤ T i → InjOn (α i) (Icc s r) → ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
      (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ α i '' Ioo s r) → MapsTo f (halfDisk R) (points U \ K) →
        Tendsto (fun z => hvalue M (f z) - hvalue M' (f z)) (𝓝[IGBlueprint.H] 0) (𝓝 k))
    (x : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧
      ∀ z ∈ connectedComponentIn (points U \ K) x ∩ O, |hvalue (M - M') z - k| ≤ a := by
  have hWo : IsOpen (points U \ K) := U.isOpen.sdiff hK.isClosed
  have hd : HarmonicDist (M - M') (points U \ K) := HD.sub hM hM'
  set Q : ℂ → ℝ := hvalue (shift (M - M') (-k)) with hQ
  have hval : ∀ w ∈ points U \ K, Q w = hvalue M w - hvalue M' w + -k := fun w hw => by
    rw [hQ, HD.value_shift hWo sdiff_subset hd _ hw, HD.value_sub hWo sdiff_subset hM hM' hw]
  obtain ⟨V, hVU, hVs, hKV, S, hS, hSc⟩ := exists_smooth_window hUc hK hKU
  have hbank : ArcVanish (fun i => arc (α i) 0 (T i)) (points U \ K) Q :=
    arcVanish_of_charts hT hc hl fun i s r h1 h2 h3 h4 f R hf h5 h6 => by
      have h7 := (hlim i s r h1 h2 h3 h4 f R hf h5 h6).add_const (-k)
      rw [add_neg_cancel] at h7
      refine h7.congr' ?_
      have h8 : halfDisk R ∈ 𝓝[IGBlueprint.H] (0 : ℂ) := by
        have h9 := N30_2Fin.halfDisk_mem_nhdsWithin (r := R) (x := 0) ⟨by linarith [hf.pos], hf.pos⟩
        rwa [Complex.ofReal_zero] at h9
      filter_upwards [h8] with z hz
      exact (hval _ (h6 hz)).symm
  obtain ⟨O, hO, hKO, -, hb⟩ := near_all (V := V) (c := fun i => arc (α i) 0 (T i)) (Q := Q) hK hKV hVU
    (HD.value hWo sdiff_subset (N30_2Ker.harmonicDist_shift hd _)).1
    (fun g r hg hgL => chartBound_of (c := -k) (hlog _ hVU.2 hVU.1 g r hg hgL) (hlog' _ hVU.2 hVU.1 g r hg hgL)
      fun w hw => hval _ (hg.2.2.2.1 hw))
    hbank (hfin V hVs hVU hKV) hS hSc x ha
  refine ⟨O, hO, hKO, fun z hz => ?_⟩
  have hzW := connectedComponentIn_subset _ _ hz.1
  have h1 := hb z hz
  rwa [hQ, HD.value_shift hWo sdiff_subset hd _ hzW, ← sub_eq_add_neg] at h1

end IGBlueprint.PrintedP5
