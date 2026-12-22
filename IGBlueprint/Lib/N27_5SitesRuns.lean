import IGBlueprint.Lib.N27_5SitesBase
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N30_1CanonicalPartClock
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N17_2Window

/-! Node 27.5, sites: the runs of a part of a curve from its start, and the
runs of the exit path at a large window read at the small windows. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N20_0 N4_3Rep

local notation "I" => unitInterval

/-- The constant clock representative of a nontrivial curve has no pauses. -/
theorem rep_no_constant {c : Curve} (hc : c.Nontrivial) :
    ∀ a b : I, a < b → ∃ x ∈ Icc a b, c.rep x ≠ c.rep a := by
  have hspec : Curve.ofRaw c.rep = c ∧
      ∀ t : I, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 :=
    Classical.epsilon_spec (p := fun p : RawCurve => Curve.ofRaw p = c ∧
      ∀ t : I, Curve.clock p t = (t : ℝ) * Curve.clock p 1) (N4_3Rep.hasRep c)
  have hL : 0 < Curve.clock c.rep 1 := by
    rcases (N4_3Rep.clock_nonneg c.rep 1).lt_or_eq with h | h
    · exact h
    exfalso
    have hconst : ∀ t : I, c.rep t = c.rep 0 := fun t => by
      refine (N4_3Rep.eq_of_clock_eq c.rep (a := 0) (b := t) t.2.1 ?_).symm
      rw [N4_3Rep.clock_zero, hspec.2 t, ← h, mul_zero]
    obtain ⟨x, hx, y, hy, hxy⟩ := hc
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    apply hxy
    rw [N1_1.run_mk c ha, N1_1.run_mk c hb, hconst, hconst ⟨b, hb⟩]
  intro a b hab
  by_contra h
  push_neg at h
  have h1 := h b ⟨hab.le, le_rfl⟩
  have h2 : Curve.clock c.rep a = Curve.clock c.rep b :=
    N1_1.clock_eq_of_const c.rep hab.le fun t h3 h4 => h t ⟨h3, h4⟩
  rw [hspec.2 a, hspec.2 b] at h2
  exact absurd (mul_right_cancel₀ hL.ne' h2) (ne_of_lt (show (a : ℝ) < b from hab))

/-- A part from the start runs through the curve with an increasing clock. -/
theorem part_clock {c : Curve} (hc : c.Nontrivial) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∃ H : ℝ → ℝ, Continuous H ∧ Monotone H ∧ StrictMonoOn H I ∧ H 0 = 0 ∧ H 1 = u ∧
      ∀ y ∈ I, (c.part 0 u).run y = c.run (H y) := by
  have hraw := rep_no_constant hc
  have hofRaw : Curve.ofRaw c.rep = c := by
    exact (Classical.epsilon_spec (p := fun p : RawCurve => Curve.ofRaw p = c ∧
      ∀ t : I, Curve.clock p t = (t : ℝ) * Curve.clock p 1) (N4_3Rep.hasRep c)).1
  have hq := N30_1CanonicalPartClock.partP_no_constant hraw le_rfl hu hu1
  rw [hofRaw] at hq
  obtain ⟨E, hE, hEi, h0, h1, hrun⟩ := N30_1RawClock.exists_raw_clock hq
  have hs0 : E.symm 0 = 0 := E.symm_apply_eq.2 h0.symm
  have hs1 : E.symm 1 = 1 := E.symm_apply_eq.2 h1.symm
  refine ⟨fun y => u * (E.symm (projIcc 0 1 zero_le_one y) : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (continuous_subtype_val.comp (E.symm.continuous.comp
      continuous_projIcc))
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (hEi.monotone (monotone_projIcc zero_le_one hab)) hu.le
  · intro a ha b hb hab
    refine mul_lt_mul_of_pos_left (hEi ?_) hu
    rw [projIcc_of_mem zero_le_one ha, projIcc_of_mem zero_le_one hb]
    exact hab
  · show u * (E.symm (projIcc 0 1 zero_le_one 0) : ℝ) = 0
    rw [projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hs0]
    exact mul_zero u
  · show u * (E.symm (projIcc 0 1 zero_le_one 1) : ℝ) = u
    rw [projIcc_right, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, hs1]
    exact mul_one u
  · intro y hy
    have h := hrun (E.symm ⟨y, hy⟩)
    rw [E.apply_symm_apply] at h
    rw [N4_5B.part_eq c 0 u]
    change (Curve.ofRaw _).run y = c.run (u * (E.symm (projIcc 0 1 zero_le_one y) : ℝ))
    rw [projIcc_of_mem zero_le_one hy]
    refine h.trans ?_
    change c.run (0 + (u - 0) * (E.symm ⟨y, hy⟩ : ℝ)) = c.run (u * (E.symm ⟨y, hy⟩ : ℝ))
    rw [zero_add, sub_zero]

/-- A part of a curve from its start keeps exactly the runs ending before the cut. -/
theorem runs_part {D : Window} {c J : Curve} (hc : c.Nontrivial) {u : ℝ} (hu : 0 < u)
    (hu1 : u ≤ 1) :
    Runs D (c.part 0 u) J ↔ ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < u ∧
      MapsTo c.run (Icc 0 t) (onSphere D) ∧ Disjoint (c.run '' Ico 0 s) J.trace ∧
      InjOn c.run (Icc s t) ∧ c.part s t = J := by
  obtain ⟨H, hHc, hHm, hHs, h0, h1, hrun⟩ := part_clock hc hu hu1
  set d := c.part 0 u with hd
  have hmem : ∀ y ∈ I, H y ∈ Icc 0 u := fun y hy =>
    ⟨h0 ▸ hHm hy.1, h1 ▸ hHm hy.2⟩
  have himg : ∀ a b : ℝ, a ≤ b → H '' Icc a b = Icc (H a) (H b) := fun a b hab =>
    ((hHm.monotoneOn _).image_Icc_subset).antisymm (intermediate_value_Icc hab hHc.continuousOn)
  -- transport of the three conditions and of the part
  have key : ∀ s' t' : ℝ, 0 < s' → s' < t' → t' < 1 →
      ((MapsTo d.run (Icc 0 t') (onSphere D) ↔ MapsTo c.run (Icc 0 (H t')) (onSphere D)) ∧
      (Disjoint (d.run '' Ico 0 s') J.trace ↔ Disjoint (c.run '' Ico 0 (H s')) J.trace) ∧
      (InjOn d.run (Icc s' t') ↔ InjOn c.run (Icc (H s') (H t'))) ∧
      d.part s' t' = c.part (H s') (H t')) := by
    intro s' t' hs hst ht
    have hsI : s' ∈ I := ⟨hs.le, (hst.trans ht).le⟩
    have htI : t' ∈ I := ⟨(hs.trans hst).le, ht.le⟩
    have hsub : Icc 0 t' ⊆ I := Icc_subset_Icc le_rfl ht.le
    have hsub2 : Icc s' t' ⊆ I := Icc_subset_Icc hs.le ht.le
    have hIco : Ico 0 s' ⊆ I := fun x hx => ⟨hx.1, hx.2.le.trans hsI.2⟩
    have himg0 : H '' Icc 0 t' = Icc 0 (H t') := by rw [himg 0 t' htI.1, h0]
    have himgIco : H '' Ico 0 s' = Ico 0 (H s') := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨(hmem x (hIco hx)).1, hHs (hIco hx) hsI hx.2⟩
      · intro y hy
        have h2 : y ∈ H '' Icc 0 s' := by
          rw [himg 0 s' hs.le, h0]
          exact ⟨hy.1, hy.2.le⟩
        obtain ⟨x, hx, rfl⟩ := h2
        refine ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 fun h => ?_⟩, rfl⟩
        rw [h] at hy
        exact lt_irrefl _ hy.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · intro h y hy
        rw [← himg0] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [← hrun x (hsub hx)]
        exact h hx
      · intro h x hx
        rw [hrun x (hsub hx)]
        exact h (himg0 ▸ mem_image_of_mem H hx)
    · have e : d.run '' Ico 0 s' = c.run '' Ico 0 (H s') := by
        rw [← himgIco, image_image]
        exact image_congr fun x hx => hrun x (hIco hx)
      rw [e]
    · have e : H '' Icc s' t' = Icc (H s') (H t') := himg _ _ hst.le
      have hEq : EqOn d.run (c.run ∘ H) (Icc s' t') := fun x hx => hrun x (hsub2 hx)
      have hHinj : InjOn H (Icc s' t') := (hHs.mono hsub2).injOn
      rw [hEq.injOn_iff, ← e]
      constructor
      · intro h
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        rw [h hx hy hxy]
      · intro h x hx y hy hxy
        exact hHinj hx hy (h (mem_image_of_mem H hx) (mem_image_of_mem H hy) hxy)
    · have hlt : H s' < H t' := hHs hsI htI hst
      have hpos : 0 < H t' - H s' := sub_pos.2 hlt
      have haff : ∀ x ∈ I, s' + (t' - s') * x ∈ Icc s' t' := fun x hx =>
        ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      set φ : ℝ → ℝ := fun x => (H (s' + (t' - s') * x) - H s') / (H t' - H s') with hφ
      have hφmem : ∀ x ∈ I, φ x ∈ I := by
        intro x hx
        have h2 := haff x hx
        refine ⟨div_nonneg (sub_nonneg.2 (hHm h2.1)) hpos.le, ?_⟩
        rw [hφ]
        exact (div_le_one hpos).2 (by linarith [hHm h2.2])
      have hF : ContinuousOn (fun x => c.run (H s' + (H t' - H s') * x)) I :=
        ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
      have e1 : d.part s' t' =
          Curve.ofFun ((fun x => c.run (H s' + (H t' - H s') * x)) ∘ φ) := by
        refine N5_2.ofFun_congr fun x hx => ?_
        have h2 := hsub2 (haff x hx)
        rw [hrun _ h2]
        change c.run (H (s' + (t' - s') * x)) = c.run (H s' + (H t' - H s') * φ x)
        congr 1
        simp only [hφ]
        rw [mul_div_cancel₀ _ hpos.ne']
        ring
      rw [e1]
      refine N5_2.ofFun_comp hF hφmem ?_ ?_ ?_ ?_
      · exact (((hHc.comp (by fun_prop)).sub continuous_const).div_const _).continuousOn
      · intro a _ b _ hab
        refine div_le_div_of_nonneg_right (sub_le_sub_right (hHm ?_) _) hpos.le
        nlinarith
      · simp only [hφ, mul_zero, add_zero, sub_self, zero_div]
      · simp only [hφ, mul_one, add_sub_cancel]
        exact div_self hpos.ne'
  unfold Runs
  constructor
  · rintro ⟨s', t', hs, hst, ht, hM, hDis, hInj, hPart⟩
    have hsI : s' ∈ I := ⟨hs.le, (hst.trans ht).le⟩
    have htI : t' ∈ I := ⟨(hs.trans hst).le, ht.le⟩
    obtain ⟨k1, k2, k3, k4⟩ := key s' t' hs hst ht
    refine ⟨H s', H t', ?_, hHs hsI htI hst, ?_, k1.1 hM, k2.1 hDis, k3.1 hInj, k4 ▸ hPart⟩
    · rw [← h0]
      exact hHs (left_mem_Icc.2 zero_le_one) hsI hs
    · rw [← h1]
      exact hHs htI (right_mem_Icc.2 zero_le_one) ht
  · rintro ⟨s, t, hs, hst, ht, hM, hDis, hInj, hPart⟩
    have hsur : ∀ y ∈ Icc 0 u, ∃ x ∈ I, H x = y := by
      intro y hy
      have h2 : y ∈ H '' Icc 0 1 := by
        rw [himg 0 1 zero_le_one, h0, h1]
        exact hy
      exact h2
    obtain ⟨s', hs'I, rfl⟩ := hsur s ⟨hs.le, (hst.trans ht).le⟩
    obtain ⟨t', ht'I, rfl⟩ := hsur t ⟨(hs.trans hst).le, ht.le⟩
    have hs' : 0 < s' := by
      refine lt_of_not_ge fun h => ?_
      have := h0 ▸ hHm h
      linarith
    have hst' : s' < t' := by
      refine lt_of_not_ge fun h => ?_
      exact absurd (hHm h) (not_le.2 hst)
    have ht' : t' < 1 := by
      refine lt_of_not_ge fun h => ?_
      have := h1 ▸ hHm h
      linarith
    obtain ⟨k1, k2, k3, k4⟩ := key s' t' hs' hst' ht'
    exact ⟨s', t', hs', hst', ht', k1.2 hM, k2.2 hDis, k3.2 hInj, k4.trans hPart⟩

/-- A run of the exit path at a large window is a run at one of the small windows. -/
theorem runs_exit_iff {D V : Window} {z : ℂ} {J : Curve} {e : PlaneRay}
    (he : e ∈ PrefixRegular) (hs : e.stoppedAt V) (hV : 0 ∈ points V) (B O : ℕ → Window)
    (hBO : ∀ n, 0 ∈ points (B n) ∧ IsConnected (points (B n)) ∧ insideCompactly (B n) (O n))
    (hcov : ∀ K G : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → IsOpen G → K ⊆ G →
      ∃ n, K ⊆ points (B n) ∧ closure (points (O n)) ⊆ G) :
    Runs D ((pathAt V e).map (translate z)) J ↔
      ∃ n, closure (points (O n)) ⊆ points V ∧
        (∀ w ∈ closure (points (O n)), w + z ∈ points D) ∧
        Runs D ((pathAt (B n) e).map (translate z)) J := by
  have hec : planeContinuous e = e := if_pos he.1
  set sV := e.exitTime V with hsV
  have hcont : Continuous (translate z) := (Homeomorph.addRight z).onePointCongr.continuous
  set Q : ℝ → Sph := fun x => translate z (prefixFun e sV x) with hQ
  have hQc : Continuous Q := hcont.comp (continuous_prefixFun he sV)
  set q : RawCurve := ⟨fun t => Q t, hQc.comp continuous_subtype_val⟩ with hq
  have hpath : ∀ W : Window, (pathAt W e).map (translate z) =
      Curve.ofFun (fun x => translate z (prefixFun e (e.exitTime W) x)) := by
    intro W
    have h1 : pathAt W e = Curve.ofFun (prefixFun e (e.exitTime W)) := by
      unfold pathAt
      rw [hec, prefixRead]
      symm
      refine N17_2Chart.ofFun_eq fun t => ?_
      simp only [rawPrefix, dif_pos he, ContinuousMap.coe_mk]
    rw [h1, N5_2.map_ofFun (continuous_prefixFun he _).continuousOn hcont]
    rfl
  set d := (pathAt V e).map (translate z) with hd
  have hdq : d = Curve.ofRaw q :=
    (hpath V).trans (N17_2Chart.ofFun_eq fun t => rfl)
  set g : ℝ → ℂ := fun x => if x ≤ 0 then 0 else e.η (sV + Real.log x) with hg
  have hgpt : ∀ x, prefixFun e sV x = pt (g x) := by
    intro x
    by_cases h : x ≤ 0
    · simp only [prefixFun, hg, if_pos h]
    · simp only [prefixFun, hg, if_neg h]
  have htr : ∀ w : ℂ, translate z (pt w) = pt (w + z) := fun w => rfl
  have hQg : ∀ x, Q x = pt (g x + z) := fun x => by
    simp only [hQ, hgpt x, htr]
  have hptc : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
  have hgc : Continuous g := by
    refine hptc.continuous_iff.2 ?_
    have e1 : pt ∘ g = prefixFun e sV := funext fun x => (hgpt x).symm
    rw [e1]
    exact continuous_prefixFun he sV
  have hg0 : g 0 = 0 := by simp only [hg, le_refl, if_true]
  -- the small windows
  have hsmall : ∀ n, points (B n) ⊆ points V → ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      g lam ∉ points (B n) ∧ 0 < StrongMarkov.phr q lam ∧ StrongMarkov.phr q lam ≤ 1 ∧ d.Nontrivial ∧
      (pathAt (B n) e).map (translate z) = d.part 0 (StrongMarkov.phr q lam) := by
    intro n hBV
    set S := {s : ℝ | e.η s ∉ points (B n)} with hS
    have hVS : e.η sV ∉ points V := hs.1
    have hne : S.Nonempty := ⟨sV, fun h => hVS (hBV h)⟩
    have hclosed : IsClosed S := (B n).isOpen.isClosed_compl.preimage he.1.1.2
    have hbdd : BddBelow S := by
      have h := (prefixRegular_tendsto he).eventually ((B n).isOpen.mem_nhds (hBO n).1)
      obtain ⟨T, hT⟩ := eventually_atBot.1 h
      refine ⟨T, fun s hsS => ?_⟩
      by_contra hc
      exact hsS (hT s (not_le.1 hc).le)
    set sB := e.exitTime (B n) with hsB
    have hmemB : sB ∈ S := hclosed.csInf_mem hne hbdd
    have hle : sB ≤ sV := csInf_le hbdd (fun h => hVS (hBV h))
    set lam := Real.exp (sB - sV) with hlam
    have hlam0 : 0 < lam := Real.exp_pos _
    have hlam1 : lam ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 hle)
    have hlamI : lam ∈ I := ⟨hlam0.le, hlam1⟩
    have hglam : g lam = e.η sB := by
      rw [show g lam = e.η (sV + Real.log lam) from if_neg (not_le.2 hlam0), hlam, Real.log_exp]
      congr 1
      ring
    have hgB : g lam ∉ points (B n) := hglam ▸ hmemB
    have hqne : q ⟨0, unitInterval.zero_mem⟩ ≠ q ⟨lam, hlamI⟩ := by
      change Q 0 ≠ Q lam
      rw [hQg, hQg, hg0]
      intro h
      have h2 := add_right_cancel (hptc.injective h)
      exact hgB (h2 ▸ (hBO n).1)
    have hL : 0 < Curve.clock q 1 := by
      rcases (N4_3Rep.clock_nonneg q 1).lt_or_eq with h | h
      · exact h
      exfalso
      have h3 : Curve.clock q ⟨lam, hlamI⟩ = 0 :=
        le_antisymm ((N4_3Rep.clock_mono q (b := 1) hlam1).trans h.symm.le)
          (N4_3Rep.clock_nonneg _ _)
      have h4 := N4_3Rep.eq_of_clock_eq q (a := ⟨0, unitInterval.zero_mem⟩)
        (b := ⟨lam, hlamI⟩) hlam0.le (by
          rw [h3]
          exact N4_3Rep.clock_zero q)
      exact hqne h4
    have hr : ∀ x ∈ I, d.run (StrongMarkov.phr q x) = Q x := by
      intro x hx
      rw [hdq, StrongMarkov.run_phr hL, projIcc_of_mem zero_le_one hx]
      rfl
    have hr0 : d.run 0 = Q 0 := by
      have h := hr 0 unitInterval.zero_mem
      rwa [StrongMarkov.phr_zero hL] at h
    have hne0 : Q 0 ≠ Q lam := hqne
    have hu0 : 0 < StrongMarkov.phr q lam := by
      refine lt_of_le_of_ne (StrongMarkov.phr_mem q lam).1 fun h => hne0 ?_
      rw [← hr0, ← hr lam hlamI, ← h]
    refine ⟨lam, hlam0, hlam1, hgB, hu0, (StrongMarkov.phr_mem q lam).2, ?_, ?_⟩
    · refine ⟨d.run 0, ⟨0, unitInterval.zero_mem, rfl⟩, d.run (StrongMarkov.phr q lam),
        ⟨_, StrongMarkov.phr_mem q lam, rfl⟩, ?_⟩
      rw [hr0, hr lam hlamI]
      exact hne0
    · have h := StrongMarkov.part_ofRaw hL unitInterval.zero_mem hlamI hlam0.le
      rw [StrongMarkov.phr_zero hL, ← hdq] at h
      rw [h, hpath (B n)]
      refine N5_2.ofFun_congr fun x hx => ?_
      have hx' : lam * x ∈ I := ⟨mul_nonneg hlam0.le hx.1, mul_le_one₀ hlam1 hx.1 hx.2⟩
      rw [zero_add, sub_zero, projIcc_of_mem zero_le_one hx']
      change translate z (prefixFun e sB x) = translate z (prefixFun e sV (lam * x))
      congr 1
      by_cases h0 : x ≤ 0
      · have : lam * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam0.le h0
        simp only [prefixFun, if_pos h0, if_pos this]
      · have h1 : 0 < x := not_le.1 h0
        have h2 : ¬ lam * x ≤ 0 := not_le.2 (mul_pos hlam0 h1)
        simp only [prefixFun, if_neg h0, if_neg h2]
        rw [Real.log_mul hlam0.ne' h1.ne', hlam, Real.log_exp]
        congr 2
        ring
  have hinside : ∀ n, closure (points (O n)) ⊆ points V → points (B n) ⊆ points V :=
    fun n h => subset_closure.trans ((hBO n).2.2.2.trans (subset_closure.trans h))
  constructor
  · rintro ⟨s, t, hs0, hst, ht1, hM, hDis, hInj, hPart⟩
    have hL : 0 < Curve.clock q 1 := by
      rcases (N4_3Rep.clock_nonneg q 1).lt_or_eq with h | h
      · exact h
      exfalso
      have hconst : ∀ x : I, q x = q 0 := fun x => by
        refine (N4_3Rep.eq_of_clock_eq q (a := 0) (b := x) x.2.1 ?_).symm
        rw [N4_3Rep.clock_zero]
        exact le_antisymm (N4_3Rep.clock_nonneg _ _)
          ((N4_3Rep.clock_mono q (b := 1) x.2.2).trans h.symm.le)
      have hdc : d = Curve.ofFun (fun _ => q 0) := by
        rw [hdq]
        exact (N17_2Chart.ofFun_eq fun x => hconst x).symm
      have hrc : ∀ y ∈ I, d.run y = q 0 := by
        intro y hy
        have h2 : d.run y ∈ d.trace := mem_image_of_mem _ hy
        have h3 : d.trace = range (fun _ : I => q 0) := by
          rw [hdc, show Curve.ofFun (fun _ => q 0) = Curve.ofRaw (ContinuousMap.const I (q 0)) from
            N17_2Chart.ofFun_eq fun _ => rfl, N4_1.trace_ofRaw]
          rfl
        rw [h3] at h2
        obtain ⟨_, h4⟩ := h2
        exact h4.symm
      have h3 := hInj (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) ((hrc s ⟨hs0.le, (hst.trans ht1).le⟩).trans (hrc t ⟨(hs0.trans hst).le, ht1.le⟩).symm)
      exact hst.ne h3
    have hphr : t ∈ StrongMarkov.phr q '' Icc 0 1 := by
      refine intermediate_value_Icc zero_le_one (StrongMarkov.continuous_phr q).continuousOn ?_
      rw [StrongMarkov.phr_zero hL, StrongMarkov.phr_one hL]
      exact ⟨(hs0.trans hst).le, ht1.le⟩
    obtain ⟨x, hxI, hxt⟩ := hphr
    have hr : ∀ y ∈ I, d.run (StrongMarkov.phr q y) = Q y := by
      intro y hy
      rw [hdq, StrongMarkov.run_phr hL, projIcc_of_mem zero_le_one hy]
      rfl
    have hx1 : x < 1 := by
      refine lt_of_le_of_ne hxI.2 fun h => ?_
      rw [h, StrongMarkov.phr_one hL] at hxt
      exact ht1.ne hxt.symm
    set K := g '' Icc 0 x with hK
    have hKV : K ⊆ points V := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases h0 : y ≤ 0
      · simp only [hg, if_pos h0]
        exact hV
      · simp only [hg, if_neg h0]
        refine hs.2.1 _ ?_
        have := Real.log_neg (not_le.1 h0) (hy.2.trans_lt hx1)
        linarith
    have hKD : ∀ w ∈ K, w + z ∈ points D := by
      rintro _ ⟨y, hy, rfl⟩
      have hyI : y ∈ I := ⟨hy.1, hy.2.trans hxI.2⟩
      have h1 : StrongMarkov.phr q y ∈ Icc 0 t :=
        ⟨(StrongMarkov.phr_mem q y).1, hxt ▸ StrongMarkov.monotone_phr q hy.2⟩
      have h2 := hM h1
      rw [hr y hyI, hQg] at h2
      obtain ⟨w, hw, hwe⟩ := h2
      exact hptc.injective hwe ▸ hw
    set G := points V ∩ {w : ℂ | w + z ∈ points D} with hG
    have hGo : IsOpen G := V.isOpen.inter (D.isOpen.preimage (continuous_id.add continuous_const))
    obtain ⟨n, hKB, hOG⟩ := hcov K G (isCompact_Icc.image hgc)
      ((isConnected_Icc hxI.1).image g hgc.continuousOn)
      ⟨0, left_mem_Icc.2 hxI.1, hg0⟩ hGo (fun w hw => ⟨hKV hw, hKD w hw⟩)
    have hOV : closure (points (O n)) ⊆ points V := fun w hw => (hOG hw).1
    obtain ⟨lam, hlam0, hlam1, hglam, hu0, hu1, hnt, hpart⟩ := hsmall n (hinside n hOV)
    have hxlam : x < lam := by
      refine lt_of_not_ge fun h => hglam (hKB ?_)
      exact mem_image_of_mem g ⟨hlam0.le, h⟩
    have htu : t < StrongMarkov.phr q lam := by
      refine lt_of_le_of_ne (hxt ▸ StrongMarkov.monotone_phr q hxlam.le) fun h => hglam ?_
      have h1 := hr x hxI
      have h2 := hr lam ⟨hlam0.le, hlam1⟩
      rw [hxt, h, h2, hQg, hQg] at h1
      rw [add_right_cancel (hptc.injective h1)]
      exact hKB (mem_image_of_mem g (right_mem_Icc.2 hxI.1))
    refine ⟨n, hOV, fun w hw => (hOG hw).2, ?_⟩
    rw [hpart]
    exact (runs_part hnt hu0 hu1).2 ⟨s, t, hs0, hst, htu, hM, hDis, hInj, hPart⟩
  · rintro ⟨n, hOV, _, hrun⟩
    obtain ⟨lam, _, _, _, hu0, hu1, hnt, hpart⟩ := hsmall n (hinside n hOV)
    rw [hpart] at hrun
    obtain ⟨s, t, hs0, hst, htu, hM, hDis, hInj, hPart⟩ := (runs_part hnt hu0 hu1).1 hrun
    exact ⟨s, t, hs0, hst, htu.trans_le hu1, hM, hDis, hInj, hPart⟩

end IGBlueprint.Lib.N27_5
