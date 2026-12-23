import IGBlueprint.Lib.N11_4Model

/-!
# Node 11.4: the tubes along a model, held beyond their nominal level

`exists_tubes_held` is `exists_tubes` of `N11_4Model` (other group) with the same proof, but the broad
tube is cut at the last time at which the model is beyond `(n1 + 37/20) L` instead of `(n1 + 1/2) L`; its
last patch is `e.near (n1 L)` as before.  `Ordered`: the order of the discs, and the point of the cut.
This is what the clause `Guarded` (`N11_4AdmFix`) needs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Md
open IGBlueprint IGBlueprint.Lib
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
attribute [-instance] IGBlueprint.curveTopology
attribute [local irreducible] sdist

local notation "I" => unitInterval

/-- The centres of the discs run along `m` towards its start, in steps shorter than the radius; the
first `M` of them end where `m` is for the last time beyond the level `n1 + 37/20`. -/
structure Ordered (L n1 : ℝ) (m : Curve) (p : ℕ → ℝ) (ρ : ℝ) (M K : ℕ) : Prop where
  anti : ∀ i < K, p (i + 1) ≤ p i
  step : ∀ i < K, ∀ u ∈ Icc (p (i + 1)) (p i), sdist (m.run (p i)) (m.run u) < ρ
  one : 1 ≤ M
  cut : ∃ s ∈ I, p M ≤ s ∧ s ≤ p (M - 1) ∧ ¬ low (-((n1 + 37 / 20) * L)) (m.run s) ∧
    low (-((n1 + 9 / 5) * L)) (m.run s)

theorem exists_tubes_held {m : Curve} {H : ℂ ≃ₜ ℂ} {σ : ℝ → ℝ} (h : Charted m H σ) (e : End) {L : ℝ}
    (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0)
    (hbelow : ∀ z ∈ closedBall (0 : ℂ) 10, level (pt (H z)) < -(L / 10))
    (h30 : low (-(30 * L)) (m.run 0)) (hret : noReturn 0 (L / 10) m)
    (hdeep : noReturn (-(20 * L)) (L / 10) m)
    {n1 n2 : ℝ} (h1 : 1 ≤ n1) (h12 : n1 + 2 ≤ n2) (h2 : n2 ≤ 19) {r : ℝ} (hr : 0 < r) :
    ∃ (p : ℕ → ℝ) (ρ : ℝ) (M K : ℕ), 0 < ρ ∧ ρ ≤ r ∧ M ≤ K ∧
      (∀ i ≤ K, p i ∈ Icc 0 (σ (-(3 / 2)))) ∧ (∀ i ≤ K, high (-(21 * L)) (m.run (p i))) ∧
      (∀ i < K, N11_4D.disc (e.turn (m.run (p i))) ρ ⊆
        e.near (-L) ∩ ((box e H).F '' rearSet)ᶜ) ∧
      (∀ c, (tubeOf e H m p ρ L n2 K).follows c → (tubeOf e H m p ρ L n1 M).follows c) ∧
      Ordered L n1 m p ρ M K ∧
      ∃ η > 0, ∀ (d : Curve) (a b : ℝ) (φ : ℝ → ℝ), d.Simple → 0 ≤ a → b ≤ 1 →
        StrictMonoOn φ I → ContinuousOn φ I → φ 0 = a → φ 1 = b →
        (∀ y ∈ I, sdist (e.turn (d.run (φ y))) (m.run y) < η) → Outside e L a b d →
          N11_4P.Passing (box e H) d ∧
          (tubeOf e H m p ρ L n1 M).follows ((box e H).toV d).rev ∧
          (tubeOf e H m p ρ L n2 K).follows ((box e H).toV d).rev := by
  classical
  have h12' : n1 ≤ n2 := by linarith
  set q := n1 + 27 / 20 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith
  have hq2 : q ≤ n2 := by rw [hq]; linarith
  set c : ℝ → Sph := fun s => e.turn (m.run s) with hcdef
  have hcI : ContinuousOn c I := (turn_cont e).comp_continuousOn (N11_3Fin.run_cont m)
  have hsub10 : ∀ x ∈ Icc (-2 : ℝ) 2, x ∈ Icc (-10 : ℝ) 10 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx32 : (-(3 / 2) : ℝ) ∈ Icc (-10 : ℝ) 10 := ⟨by norm_num, by norm_num⟩
  have hx14 : ((1 / 4) : ℝ) ∈ Icc (-10 : ℝ) 10 := ⟨by norm_num, by norm_num⟩
  have hx1 : (-1 : ℝ) ∈ Icc (-10 : ℝ) 10 := ⟨by norm_num, by norm_num⟩
  have hball : ∀ x ∈ Icc (-10 : ℝ) 10, (x : ℂ) ∈ closedBall (0 : ℂ) 10 := by
    intro x hx
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 hx
  set t1 := σ (-(3 / 2)) with ht1def
  set t2 := σ (1 / 4) with ht2def
  have ht1I : t1 ∈ I := Ioo_subset_Icc_self (h.maps hx32)
  have ht2I : t2 ∈ I := Ioo_subset_Icc_self (h.maps hx14)
  have h12t : t1 ≤ t2 := (h.mono hx32 hx14 (by norm_num)).le
  have hm1 : m.run t1 = pt (H ((-(3 / 2) : ℝ) : ℂ)) := h.on _ hx32
  -- before the box the model stays low
  have hbefore : ∀ u ∈ Icc 0 t1, low L (m.run u) := by
    intro u hu
    have hlow1 : low (0 - L / 10) (m.run t1) := by
      rw [hm1, zero_sub]
      exact Or.inr ⟨OnePoint.coe_ne_infty _, hbelow _ (hball _ hx32)⟩
    have hnot : ¬ high (0 + L / 10) (m.run u) := by
      rcases hu.2.lt_or_eq with hlt | heq
      · exact fun hh => hret u t1 hu.1 hlt ht1I.2 hh hlow1
      · rw [heq, hm1, zero_add]
        rintro (hh | ⟨-, hh⟩)
        · exact OnePoint.coe_ne_infty _ hh
        · linarith [hbelow _ (hball _ hx32)]
    by_cases h00 : m.run u = pt 0
    · exact Or.inl h00
    refine Or.inr ⟨fun hp => hnot (Or.inl hp), ?_⟩
    by_contra hlv
    exact hnot (Or.inr ⟨h00, by linarith [not_lt.1 hlv]⟩)
  -- the last times at which the model is beyond the levels `n1 L`, `n2 L`
  have hnotlow : ∀ n : ℝ, 1 ≤ n → ¬ low (-((n + 1 / 2) * L)) (m.run t1) := by
    intro n hn
    rw [hm1]
    obtain ⟨hl, h0⟩ := hlev _ (hball _ hx32)
    rw [abs_lt] at hl
    rintro (hh | ⟨-, hh⟩)
    · exact h0 hh
    · nlinarith [hl.1]
  have hstart : ∀ n : ℝ, n ≤ 19 → low (-((n + 1 / 2) * L)) (m.run 0) := fun n hn =>
    low_mono (by nlinarith) h30
  obtain ⟨s1, hs1, hs1t, hs1n, hs1l⟩ :=
    exists_exit m (hstart q (hq2.trans h2)) ht1I (hnotlow q hq1)
  obtain ⟨s2, hs2, hs2t, hs2n, hs2l⟩ :=
    exists_exit m (hstart n2 h2) ht1I (hnotlow n2 (h1.trans h12'))
  have hs21 : s2 ≤ s1 := by
    by_contra hlt
    exact hs1n (low_mono (by nlinarith) (hs2l s1 ⟨hs1.1.le, not_le.1 hlt⟩))
  have hfar : ∀ (n s : ℝ), 0 < s → s ≤ 1 →
      (∀ u ∈ Ico 0 s, low (-((n + 1 / 2) * L)) (m.run u)) →
      c '' Icc 0 s ⊆ e.near (n * L) := by
    rintro n s hs hs1' hl _ ⟨u, hu, rfl⟩
    change low (-(n * L)) (e.turn (e.turn (m.run u)))
    rw [turn_turn]
    rcases hu.2.lt_or_eq with hlt | heq
    · exact low_mono (by nlinarith) (hl u ⟨hu.1, hlt⟩)
    · rw [heq]
      exact low_of_left m hs hs1' (by nlinarith) hl
  have hN1 : c '' Icc 0 s1 ⊆ e.near (n1 * L) := (hfar q s1 hs1.1 hs1.2 hs1l).trans
    (near_mono (mul_le_mul_of_nonneg_right (by rw [hq]; linarith) hL.le))
  have hN2 := hfar n2 s2 hs2.1 hs2.2 hs2l
  -- the stretch of the model before the box lies in the patches
  set G : Set Sph := e.near (-L) ∩ ((box e H).F '' rearSet)ᶜ with hGdef
  have hG : IsOpen G := (N10_9Fin.isOpen_near e _).inter
    (rearSet_compact.image (box_cont e H)).isClosed.isOpen_compl
  have hcG : c '' Icc s2 t1 ⊆ G := by
    rintro _ ⟨s, hs, rfl⟩
    have hsI : s ∈ I := ⟨hs2.1.le.trans hs.1, hs.2.trans ht1I.2⟩
    refine ⟨?_, ?_⟩
    · change low (- -L) (e.turn (e.turn (m.run s)))
      rw [turn_turn, neg_neg]
      exact hbefore s ⟨hsI.1, hs.2⟩
    · rintro ⟨ζ, hζ, heq⟩
      rw [box_F] at heq
      have hm : m.run s = pt (H ζ) := (turn_inj e heq).symm
      obtain ⟨x, hx, hsx, hζx⟩ := h.only s hsI ζ (frame_ball hζ.1) hm
      have h3 : (-1 : ℝ) ≤ x := by
        have := hζ.2
        rwa [hζx, Complex.ofReal_re] at this
      have h4 : σ (-1) ≤ s := hsx ▸ h.mono.monotoneOn hx1 hx h3
      have h5 : t1 < σ (-1) := h.mono hx32 hx1 (by norm_num)
      linarith [hs.2]
  have hU : IsOpen ((box e H).F '' boxPatch) := by
    refine (box_openEmbedding e H).isOpenMap _ ?_
    exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hcU : c '' Icc t1 t2 ⊆ (box e H).F '' boxPatch := by
    rintro _ ⟨s, hs, rfl⟩
    have hsub : Icc (-(3 / 2) : ℝ) (1 / 4) ⊆ Icc (-10) 10 :=
      Icc_subset_Icc (by norm_num) (by norm_num)
    obtain ⟨x, hx, hxs⟩ := intermediate_value_Icc (by norm_num : (-(3 / 2) : ℝ) ≤ 1 / 4)
      (h.cont.mono hsub) hs
    refine ⟨(x : ℂ), ⟨?_, by simp⟩, ?_⟩
    · rw [Complex.ofReal_re]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [box_F, ← h.on x (hsub hx), hxs]
  obtain ⟨r1, hr1, hcol⟩ := N11_4D.collar
    (isCompact_Icc.image_of_continuousOn (hcI.mono (Icc_subset_Icc le_rfl hs1.2)))
    (N10_9Fin.isOpen_near e (n1 * L)) hN1
  obtain ⟨K, p, ρ, hK, hρ, hρr, p0, pK, hanti, hpI, hdisc, η1, hη1, hch⟩ :=
    N11_4Tu.exists_chainTube hcI hs2.1.le hs2t h12t ht2I.2 hU hG hcG hcU (lt_min hr hr1)
  have hex : ∃ i, p i ≤ s1 := ⟨K, pK ▸ hs21⟩
  obtain ⟨M, hMs, hMK, hMlt⟩ : ∃ M, p M ≤ s1 ∧ M ≤ K ∧ ∀ i < M, s1 < p i :=
    ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex (pK ▸ hs21),
      fun i hi => not_le.1 (Nat.find_min hex hi)⟩
  have hord : Ordered L n1 m p ρ M K := by
    have hs1t' : s1 < t1 := by
      refine lt_of_le_of_ne hs1t fun heq => ?_
      have hl := low_of_left m hs1.1 hs1.2 (h' := -L) (by nlinarith) hs1l
      rw [heq, hm1] at hl
      obtain ⟨hl', h0⟩ := hlev _ (hball _ hx32)
      rw [abs_lt] at hl'
      rcases hl with hh | ⟨-, hh⟩
      · exact h0 hh
      · linarith [hl'.1]
    have hM1 : 1 ≤ M := by
      by_contra hc
      obtain rfl : M = 0 := by omega
      rw [p0] at hMs
      linarith
    refine ⟨hanti, fun i hi u hu => ?_, hM1, s1, ⟨hs1.1.le, hs1.2⟩, hMs, (hMlt _ (by omega)).le, ?_, ?_⟩
    · have hself : ∀ x ∈ I, sdist (c x) (c x) < η1 := fun x _ => by
        rw [CurveBorel.sdist_self]; exact hη1
      have hd := (hch c hself).2 i hi ⟨u, hu, rfl⟩
      change sdist (c (p i)) (c u) < ρ at hd
      rwa [hcdef, sdist_turn] at hd
    · rwa [show q + 1 / 2 = n1 + 37 / 20 by rw [hq]; ring] at hs1n
    · refine low_of_left m hs1.1 hs1.2 ?_ hs1l
      rw [hq]; nlinarith
  have hp0 : ∀ i ≤ K, 0 ≤ p i := fun i hi => hs2.1.le.trans (hpI i hi).1
  have hmono : ∀ i, M ≤ i → i ≤ K → p i ≤ p M := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (hanti j (by omega)).trans (ih (by omega))
  have hdiscN : ∀ i, M ≤ i → i < K → N11_4D.disc (c (p i)) ρ ⊆ e.near (n1 * L) := by
    intro i hi hiK q hq
    refine hcol _ ⟨p i, ⟨hp0 i hiK.le, (hmono i hi hiK.le).trans hMs⟩, rfl⟩ q ?_
    exact lt_of_lt_of_le hq (hρr.trans (min_le_right _ _))
  have hshort : ∀ γ, (tubeOf e H m p ρ L n2 K).follows γ →
      (tubeOf e H m p ρ L n1 M).follows γ := by
    intro γ hγ
    have hn1 : (tubeOf e H m p ρ L n1 M).n = M + 2 := rfl
    have hn2 : (tubeOf e H m p ρ L n2 K).n = K + 2 := rfl
    refine N11_4D.follows_shorter (by omega) (by omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) hγ
    · unfold tubeOf
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [N11_4Tu.patch_first, N11_4Tu.patch_first]
      · rw [N11_4Tu.patch_disc hk0.ne' (by omega), N11_4Tu.patch_disc hk0.ne' (by omega)]
    · have hlast : (tubeOf e H m p ρ L n1 M).patch ((tubeOf e H m p ρ L n1 M).n - 1) =
          e.near (n1 * L) := by
        rw [hn1]
        exact N11_4Tu.patch_end (by omega)
      rw [hlast]
      unfold tubeOf
      by_cases hkK : k ≤ K
      · rw [N11_4Tu.patch_disc (by omega) hkK]
        exact sdiff_subset.trans (hdiscN (k - 1) (by omega) (by omega))
      · rw [N11_4Tu.patch_end (by omega)]
        exact near_mono (by nlinarith)
  obtain ⟨η0, hη0, hpass⟩ := passing_of_shadow h e hL hlev
  obtain ⟨η2, hη2, hst1⟩ := N11_4Tu.exists_stay hcI (le_refl 0)
    ((hmono M le_rfl hMK).trans (hMs.trans hs1.2)) (N10_9Fin.isOpen_near e (n1 * L))
    ((image_mono (Icc_subset_Icc le_rfl hMs)).trans hN1)
  obtain ⟨η3, hη3, hst2⟩ := N11_4Tu.exists_stay hcI (le_refl 0)
    (show p K ≤ 1 from pK ▸ hs2.2) (N10_9Fin.isOpen_near e (n2 * L)) (pK.symm ▸ hN2)
  have hhigh : ∀ i ≤ K, high (-(21 * L)) (m.run (p i)) := by
    intro i hi
    have h00 : m.run s2 ≠ pt 0 := fun hh => hs2n (Or.inl hh)
    have h199 : high (-(20 * L) + L / 10) (m.run s2) := by
      by_cases hpo : m.run s2 = pole
      · exact Or.inl hpo
      refine Or.inr ⟨h00, ?_⟩
      have : ¬level (m.run s2) < -((n2 + 1 / 2) * L) := fun hh => hs2n (Or.inr ⟨hpo, hh⟩)
      nlinarith [not_lt.1 this]
    rcases (hpI i hi).1.lt_or_eq with hlt | heq
    · have hv : ¬low (-(20 * L) - L / 10) (m.run (p i)) :=
        fun hh => hdeep s2 (p i) hs2.1.le hlt ((hpI i hi).2.trans ht1I.2) h199 hh
      have hv0 : m.run (p i) ≠ pt 0 := fun hh => hv (Or.inl hh)
      by_cases hpo : m.run (p i) = pole
      · exact Or.inl hpo
      refine Or.inr ⟨hv0, ?_⟩
      have : ¬level (m.run (p i)) < -(20 * L) - L / 10 := fun hh => hv (Or.inr ⟨hpo, hh⟩)
      nlinarith [not_lt.1 this]
    · rw [← heq]
      rcases h199 with hh | ⟨-, hh⟩
      · exact Or.inl hh
      · exact Or.inr ⟨h00, by linarith⟩
  refine ⟨p, ρ, M, K, hρ, hρr.trans (min_le_left _ _), hMK,
    fun i hi => ⟨hp0 i hi, (hpI i hi).2⟩, hhigh, hdisc, hshort,
    hord, min η0 (min η1 (min η2 η3)), lt_min hη0 (lt_min hη1 (lt_min hη2 hη3)),
    fun d a b φ hd ha hb φm φc φ0 φ1 hφ hout => ?_⟩
  obtain ⟨hP, x, hx, hσI, hσ0, htoV, -⟩ := hpass d a b φ hd ha hb φm φc φ0 φ1
    (fun y hy => (hφ y hy).trans_le (min_le_left _ _)) hout
  refine ⟨hP, ?_⟩
  set u : ℝ → Sph := fun y => d.run (φ y) with hudef
  have hu : ∀ y ∈ I, sdist (u y) (c y) < min η1 (min η2 η3) := by
    intro y hy
    have : sdist (u y) (c y) = sdist (e.turn (d.run (φ y))) (m.run y) := by
      rw [← sdist_turn e (u y) (c y)]
      simp only [hudef, hcdef, turn_turn]
    rw [this]
    exact (hφ y hy).trans_le (min_le_right _ _)
  obtain ⟨hubox, huchain⟩ := hch u fun y hy => (hu y hy).trans_le (min_le_left _ _)
  have hu2 := hst1 u fun y hy => (hu y hy).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu3 := hst2 u fun y hy => (hu y hy).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hxI : x ∈ Icc (-10 : ℝ) 10 := hsub10 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set s := σ x with hsdef
  have hsI : s ∈ I := Ioo_subset_Icc_self (h.maps hxI)
  have hs12 : s ∈ Icc t1 t2 :=
    ⟨(h.mono hx32 hxI (by linarith [hx.1])).le, (h.mono hxI hx14 (by linarith [hx.2])).le⟩
  have h0I : (0 : ℝ) ∈ I := N11_3Fin.I0
  have haφ : ∀ y ∈ I, a ≤ φ y := fun y hy => φ0 ▸ φm.monotoneOn h0I hy hy.1
  have hX : Disjoint (u '' Icc 0 s) ((box e H).F '' extSet) := by
    have h3 : Disjoint ((box e H).toV d).trace ((box e H).F '' extSet) := hP.passes.1.2
    rw [htoV] at h3
    unfold N11_3Fin.seg at h3
    refine h3.mono_left ?_
    rw [show u '' Icc 0 s = d.run '' (φ '' Icc 0 s) from (image_image _ _ _).symm,
      image_Icc_clock φm φc h0I hsI hsI.1, φ0]
    rintro _ ⟨w, hw, rfl⟩
    have hsd : 0 < φ s := hσ0
    have hw0 : 0 ≤ w := ha.trans hw.1
    have := N11_3Fin.seg_trace (N11_3Fin.run_cont d) h0I hσI
    unfold N11_3Fin.seg at this
    rw [this, uIcc_of_le hσ0.le]
    exact ⟨w, ⟨hw0, hw.2⟩, rfl⟩
  have key : ∀ (M' : ℕ) (n : ℝ), M' ≤ K → n ≤ 19 → u '' Icc 0 (p M') ⊆ e.near (n * L) →
      (tubeOf e H m p ρ L n M').follows ((box e H).toV d).rev := by
    intro M' n hM' hn hend
    obtain ⟨t, t0, t1', tl, tanti, tsub⟩ := N11_4Tu.tube_cuts (U := (box e H).F '' boxPatch)
      (N := e.near (n * L)) (X := (box e H).F '' extSet) (d := c) (ρ := ρ) hM' p0 hp0
      (fun i hi => (hpI i hi).2) hanti hubox huchain hend hs12 hX
    have tmono : ∀ i j, i ≤ j → j ≤ M' + 2 → t j ≤ t i := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ih => exact fun hk => (tanti k (by omega)).trans (ih (by omega))
    have tI : ∀ i ≤ M' + 2, t i ∈ I := fun i hi =>
      ⟨tl ▸ tmono i _ hi le_rfl, (t0 ▸ tmono 0 i (Nat.zero_le _) hi).trans hsI.2⟩
    set td : ℕ → ℝ := fun i => if i < M' + 2 then φ (t i) else 0 with htd
    have htd1 : ∀ i < M' + 2, td i = φ (t i) := fun i hi => by simp only [htd, ite_eq_left hi]
    have htd2 : td (M' + 2) = 0 := by simp only [htd, lt_irrefl, ite_false]
    have hφ0' : ∀ i ≤ M' + 2, 0 ≤ φ (t i) := fun i hi => ha.trans (haφ _ (tI i hi))
    rw [htoV]
    refine N11_4D.follows_rev_of hσ0 hσI.2 (hd.mono (Icc_subset_Icc le_rfl hσI.2)) _ td ?_ htd2 ?_ ?_
    · rw [htd1 0 (by omega), t0]
    · intro i hi
      have hi' : i < M' + 2 := hi
      by_cases hlt : i + 1 < M' + 2
      · rw [htd1 i hi', htd1 _ hlt]
        exact φm.monotoneOn (tI _ hlt.le) (tI i hi'.le) (tanti i hi')
      · rw [htd1 i hi', show i + 1 = M' + 2 by omega, htd2]
        exact hφ0' i hi'.le
    · intro i hi
      have hi' : i < M' + 2 := hi
      have himg : ∀ j < M' + 2, d.run '' Icc (φ (t (j + 1))) (φ (t j)) =
          u '' Icc (t (j + 1)) (t j) := by
        intro j hj
        rw [show u '' Icc (t (j + 1)) (t j) = d.run '' (φ '' Icc (t (j + 1)) (t j)) from
          (image_image _ _ _).symm,
          image_Icc_clock φm φc (tI _ (by omega)) (tI j hj.le) (tanti j hj)]
      by_cases hlt : i + 1 < M' + 2
      · rw [htd1 i hi', htd1 _ hlt, himg i hi']
        exact tsub i hi'
      have hiM : i = M' + 1 := by omega
      have hlast : (tubeOf e H m p ρ L n M').patch i = e.near (n * L) :=
        N11_4Tu.patch_end (by omega)
      rw [hlast, htd1 i hi', show i + 1 = M' + 2 by omega, htd2]
      rintro _ ⟨w, hw, rfl⟩
      rcases le_total w a with hwa | hwa
      · change low (-(n * L)) (e.turn (d.run w))
        exact low_mono (by nlinarith) (hout.1 w ⟨hw.1, hwa⟩)
      · have h6 : d.run w ∈ d.run '' Icc (φ (t (i + 1))) (φ (t i)) := by
          refine ⟨w, ⟨?_, hw.2⟩, rfl⟩
          rw [show i + 1 = M' + 2 by omega, tl, φ0]
          exact hwa
        rw [himg i hi'] at h6
        have h7 := tsub i hi' h6
        have h8 : (N11_4Tu.tube ((box e H).F '' boxPatch) (e.near (n * L))
            ((box e H).F '' extSet) c p ρ M').patch i = e.near (n * L) := hlast
        rwa [h8] at h7
  exact ⟨key M n1 hMK (h12'.trans h2) hu2, key K n2 le_rfl h2 hu3⟩

end IGBlueprint.Lib.N11_4Md
