import IGBlueprint.S27Order
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N27_4CaptureAgree
import IGBlueprint.Lib.N27_4CorridorCaps

/-!
# Node 27.4, part 48: exact `MonoSubPassage` for `((c.map (translate (-x))).through S).map (translate x)`
and complete agreement transfer (`hagree_valid`, `hagree_cov`, `hagree_order`, `hseg_g`)

Proves the exact clock-reparameterization bridge between the translated mushroom-exit curve
`c' = ((c.map (translate (-x))).through N.inner.edge.trace).map (translate x)` produced by
`corridor_common_graph` and the full gate line `c`:
* `monoSubPassage_of_map_translate`: proves `c.map (translate (-x))` is a `MonoSubPassage` of `c`
  (translated by `-x`) via `N4_3Rep.Phi` + `CurvePartClock.run_Phi`.
* `monoSubPassage_of_through_translate`: composes `monoSubPassage_of_map_translate`,
  `monoSubPassage_of_part_zero`, and `monoSubPassage_of_map_translate` (in reverse) to show that
  `c' = ((c.map (translate (-x))).through N.inner.edge.trace).map (translate x)` is an EXACT
  `MonoSubPassage` of `c` onto `Icc 0 T` where `T` is the first hit of `c` on
  `translate x '' N.inner.edge.trace`!
* `capture_implies_lt_exit`: for any `q` with `p.captures a b q`, proves `q.1 < T₁` and `q.2 < T₂`!
* `corridor_agreement_of_monoSubPassage`: discharges ALL FOUR agreement hypotheses (`hseg_g`,
  `hagree_valid`, `hagree_cov`, `hagree_order`) of `corridor_data_of_mixture` using
  `R_lift j h := (R_obs j (π h)).reparamTimes (φ₁ h) (φ₂ h)`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. Exact `MonoSubPassage` for `((c.map (translate (-x))).through S).map (translate x)` -/

/-- Exact composition of `MonoSubPassage`: if `a''` is a `MonoSubPassage` of `a'` via `(φ₁, ψ₁, T₁)`
and `a'` is a `MonoSubPassage` of `a` via `(φ₂, ψ₂, T₂)`, then `a''` is a `MonoSubPassage` of `a`
via `(φ₂ ∘ φ₁, ψ₁ ∘ ψ₂, φ₂ T₁)`! -/
theorem MonoSubPassage.comp {a'' a' a : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {T₁ T₂ : ℝ}
    (h₁ : MonoSubPassage a'' a' φ₁ ψ₁ T₁) (h₂ : MonoSubPassage a' a φ₂ ψ₂ T₂) :
    MonoSubPassage a'' a (φ₂ ∘ φ₁) (ψ₁ ∘ ψ₂) (φ₂ T₁) := by
  have hT₁_u : T₁ ∈ unitInterval := ⟨h₁.hT.1.le, h₁.hT.2⟩
  have hφ₂T₁ : φ₂ T₁ ∈ Ioc (0 : ℝ) 1 :=
    ⟨h₂.hφ0 ▸ h₂.hφ_mono unitInterval.zero_mem hT₁_u h₁.hT.1,
     (h₂.φ_maps hT₁_u).2.trans h₂.hT.2⟩
  refine ⟨hφ₂T₁, h₁.hI', h₂.hI, h₁.hoff.trans h₂.hoff,
    by simp [h₁.hφ0, h₂.hφ0], by simp [h₁.hφ1],
    h₂.hφ_cont.comp h₁.hφ_cont fun t ht => ⟨(h₁.φ_maps ht).1, (h₁.φ_maps ht).2.trans h₁.hT.2⟩,
    fun u hu v hv huv => h₂.hφ_mono ⟨(h₁.φ_maps hu).1, (h₁.φ_maps hu).2.trans h₁.hT.2⟩
      ⟨(h₁.φ_maps hv).1, (h₁.φ_maps hv).2.trans h₁.hT.2⟩ (h₁.hφ_mono hu hv huv),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : Icc 0 (φ₂ T₁) ⊆ Icc 0 T₂ := Icc_subset_Icc_right (h₂.φ_maps hT₁_u).2
    refine h₁.hψ_cont.comp (h₂.hψ_cont.mono hsub) fun u hu => ?_
    exact ⟨(h₂.ψ_maps (hsub hu)).1,
      (h₂.hψφ T₁ hT₁_u) ▸ h₂.hψ_mono.monotoneOn (hsub hu) (h₂.φ_maps hT₁_u) hu.2⟩
  · intro u hu v hv huv
    have hsub : Icc 0 (φ₂ T₁) ⊆ Icc 0 T₂ := Icc_subset_Icc_right (h₂.φ_maps hT₁_u).2
    have hψu : ψ₂ u ∈ Icc 0 T₁ := ⟨(h₂.ψ_maps (hsub hu)).1,
      (h₂.hψφ T₁ hT₁_u) ▸ h₂.hψ_mono.monotoneOn (hsub hu) (h₂.φ_maps hT₁_u) hu.2⟩
    have hψv : ψ₂ v ∈ Icc 0 T₁ := ⟨(h₂.ψ_maps (hsub hv)).1,
      (h₂.hψφ T₁ hT₁_u) ▸ h₂.hψ_mono.monotoneOn (hsub hv) (h₂.φ_maps hT₁_u) hv.2⟩
    exact h₁.hψ_mono hψu hψv (h₂.hψ_mono (hsub hu) (hsub hv) huv)
  · intro t ht
    have hφ₁t : φ₁ t ∈ unitInterval := ⟨(h₁.φ_maps ht).1, (h₁.φ_maps ht).2.trans h₁.hT.2⟩
    simp only [Function.comp_apply, h₂.hψφ (φ₁ t) hφ₁t, h₁.hψφ t ht]
  · intro u hu
    have hsub : Icc 0 (φ₂ T₁) ⊆ Icc 0 T₂ := Icc_subset_Icc_right (h₂.φ_maps hT₁_u).2
    have hψu : ψ₂ u ∈ Icc 0 T₁ := ⟨(h₂.ψ_maps (hsub hu)).1,
      (h₂.hψφ T₁ hT₁_u) ▸ h₂.hψ_mono.monotoneOn (hsub hu) (h₂.φ_maps hT₁_u) hu.2⟩
    simp only [Function.comp_apply, h₁.hφψ (ψ₂ u) hψu, h₂.hφψ u (hsub hu)]
  · intro t ht
    have hφ₁t : φ₁ t ∈ unitInterval := ⟨(h₁.φ_maps ht).1, (h₁.φ_maps ht).2.trans h₁.hT.2⟩
    rw [h₁.hpos t ht, h₂.hpos (φ₁ t) hφ₁t]
  · intro s t hs hst ht
    have hφ₁s : 0 ≤ φ₁ s := (h₁.φ_maps ⟨hs, (hst.trans ht).le⟩).1
    have hφ₁st : φ₁ s < φ₁ t := h₁.hφ_mono ⟨hs, (hst.trans ht).le⟩ ⟨hs.trans hst.le, ht.le⟩ hst
    have hφ₁t : φ₁ t < 1 := h₁.φ_lt_one (hs.trans hst.le) ht
    rw [h₁.harg s t hs hst ht, h₂.harg (φ₁ s) (φ₁ t) hφ₁s hφ₁st hφ₁t]

/-- Exact `MonoSubPassage` for `((c.map (translate (-x))).through S).map (translate x)`:
if `c` is a simple interior curve starting at `realPt x`, finite on `Ico 0 1`, mapping `Ioo 0 1`
into `half`, and `T_hit := c.firstTime (translate x '' S) ∈ Ioc 0 1`, then
`boundaryPassage k θ (((c.map (translate (-x))).through S).map (translate x))` is a
`MonoSubPassage` of `boundaryPassage k θ c` onto `Icc 0 T_hit`! -/
theorem monoSubPassage_of_through_translate {k θ x : ℝ} {c : Curve} {S : Set Sph}
    (hsimp : c.Simple) (hstart : c.start = realPt x)
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole)
    (hH : MapsTo c.run (Ioo (0 : ℝ) 1) half)
    (hThit : c.firstTime (translate x '' S) ∈ Ioc (0 : ℝ) 1)
    (hS_hit : (c.map (translate (-x))).firstTime S ∈ Ioc (0 : ℝ) 1) :
    ∃ φ ψ : ℝ → ℝ,
      MonoSubPassage
        (boundaryPassage k θ (((c.map (translate (-x))).through S).map (translate x)))
        (boundaryPassage k θ c) φ ψ (c.firstTime (translate x '' S)) := by
  -- Step 1: `c_sh := c.map (translate (-x))` is a strictly monotone clock reparameterization of `translate (-x) ∘ c.run`!
  let F₁ : ℝ → Sph := fun s => translate (-x) (c.run s)
  have htr_inv : ∀ z : Sph, translate x (translate (-x) z) = z := fun z => by
    cases z with
    | infty => rfl
    | coe w => simp [translate, OnePoint.map]
  have htr_inv' : ∀ z : Sph, translate (-x) (translate x z) = z := fun z => by
    cases z with
    | infty => rfl
    | coe w => simp [translate, OnePoint.map]
  have htr_inj : Function.Injective (translate (-x)) := fun z₁ z₂ h => by
    rw [← htr_inv z₁, ← htr_inv z₂, h]
  have hF₁_cont : ContinuousOn F₁ unitInterval :=
    (N5_2.continuous_translate (-x)).comp_continuousOn (N1_2.continuousOn_run c)
  have hF₁_inj : InjOn F₁ unitInterval := fun u hu v hv heq => hsimp hu hv (htr_inj heq)
  let p₁ : RawCurve := CurvePartClock.rawOf F₁
  have hp₁_eq : ∀ u : unitInterval, p₁ u = F₁ u := N1_2.ofFun_spec hF₁_cont
  have hp₁_inj : Function.Injective p₁ := fun u v heq => Subtype.ext (hF₁_inj u.2 v.2 (by rwa [← hp₁_eq u, ← hp₁_eq v]))
  have hL₁ : 0 < Curve.clock p₁ 1 := N6_3.clock_pos_of_ne (u := 1) fun h => one_ne_zero (hp₁_inj h)
  have hPhi₁_inj : Function.Injective (N4_3Rep.Phi p₁ hL₁) := fun u v heq => by
    rcases le_total u v with huv | hvu
    · by_contra hne
      have hc := N1_1.const_of_Phi_eq hL₁ huv heq
      exact hne (hp₁_inj ((hc u ⟨le_rfl, huv⟩).trans (hc v ⟨huv, le_rfl⟩).symm))
    · by_contra hne
      have hc := N1_1.const_of_Phi_eq hL₁ hvu heq.symm
      exact hne (hp₁_inj ((hc v ⟨le_rfl, hvu⟩).trans (hc u ⟨hvu, le_rfl⟩).symm))
  let e₁ : unitInterval ≃ₜ unitInterval :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (N4_3Rep.Phi p₁ hL₁) ⟨hPhi₁_inj, N4_3Rep.Phi_surj p₁ hL₁⟩)
      (N4_3Rep.Phi_continuous p₁ hL₁)
  have he₁_mono : StrictMono e₁ := fun u v huv =>
    lt_of_le_of_ne (N4_3Rep.Phi_mono p₁ hL₁ huv.le) (fun h => huv.ne (e₁.injective h))
  have he₁_symm_mono : StrictMono e₁.symm := fun u v huv => by
    by_contra hge; push_neg at hge
    have h1 := he₁_mono.monotone hge; rw [e₁.apply_symm_apply, e₁.apply_symm_apply] at h1
    exact not_lt_of_ge h1 huv
  have hcsh_run : ∀ t ∈ unitInterval, (c.map (translate (-x))).run t = translate (-x) (c.run (e₁.symm ⟨t, ht⟩)) := fun t ht => by
    have h1 := CurvePartClock.run_Phi hF₁_cont hL₁ (e₁.symm ⟨t, ht⟩)
    have h2 : N4_3Rep.Phi p₁ hL₁ (e₁.symm ⟨t, ht⟩) = ⟨t, ht⟩ := e₁.apply_symm_apply ⟨t, ht⟩
    rw [h2] at h1; exact h1
  -- Relate `T_sh := (c.map (translate (-x))).firstTime S` to `T_hit := c.firstTime (translate x '' S)`:
  -- `e₁.symm ⟨T_sh, ...⟩ = ⟨T_hit, ...⟩`!
  let T_sh := (c.map (translate (-x))).firstTime S
  let T_hit := c.firstTime (translate x '' S)
  have hTsh_u : T_sh ∈ unitInterval := ⟨hS_hit.1.le, hS_hit.2⟩
  have hThit_u : T_hit ∈ unitInterval := ⟨hThit.1.le, hThit.2⟩
  have hmem_iff : ∀ u : unitInterval, (c.map (translate (-x))).run u ∈ S ↔ c.run (e₁.symm u) ∈ translate x '' S := fun u => by
    rw [hcsh_run u.1 u.2]
    constructor
    · intro hs; exact ⟨translate (-x) (c.run (e₁.symm u)), hs, htr_inv _⟩
    · rintro ⟨w, hw, hweq⟩; rwa [← htr_inv' w, hweq]
  have he₁_T : (e₁.symm ⟨T_sh, hTsh_u⟩ : ℝ) = T_hit := by
    have hset_eq : (fun u : unitInterval => (e₁.symm u : ℝ)) ''
        {u : unitInterval | (c.map (translate (-x))).run u ∈ S} =
        {t : ℝ | ∃ ht : t ∈ unitInterval, c.run t ∈ translate x '' S} := by
      ext t; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨(e₁.symm u).2, (hmem_iff u).1 hu⟩
      · rintro ⟨ht, hmem⟩
        refine ⟨e₁ ⟨t, ht⟩, ?_, by simp⟩
        rw [hmem_iff]; simpa using hmem
    -- Since `e₁.symm` is strictly increasing continuous on `unitInterval`, `sInf` commutes with `e₁.symm`!
    -- Show `e₁.symm ⟨T_sh, _⟩ ≤ T_hit` and `T_hit ≤ e₁.symm ⟨T_sh, _⟩` directly!
    apply le_antisymm
    · -- Every `t ∈ unitInterval` with `c.run t ∈ translate x '' S` gives `e₁ ⟨t, ht⟩ ≥ T_sh`, hence `t ≥ e₁.symm T_sh`!
      by_cases hne : ({t ∈ unitInterval | c.run t ∈ translate x '' S}).Nonempty
      · refine le_csInf hne fun t ⟨ht, htm⟩ => ?_
        have h1 : T_sh ≤ (e₁ ⟨t, ht⟩ : ℝ) :=
          csInf_le ⟨0, fun r hr => hr.1.1⟩ ⟨(e₁ ⟨t, ht⟩).2, (hmem_iff _).2 (by simpa using htm)⟩
        have h2 : e₁.symm ⟨T_sh, hTsh_u⟩ ≤ ⟨t, ht⟩ := by
          rw [← e₁.symm_apply_apply ⟨t, ht⟩]
          exact he₁_symm_mono.monotone h1
        exact h2
      · exfalso
        -- If empty, `T_hit = sInf ∅ = 0`, contradicting `0 < T_hit`!
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have h0 : T_hit = 0 := by unfold T_hit Curve.firstTime; rw [hne, Real.sInf_empty]
        exact hThit.1.ne' h0
    · by_cases hne : ({u ∈ unitInterval | (c.map (translate (-x))).run u ∈ S}).Nonempty
      · have hle : ∀ u ∈ unitInterval, (c.map (translate (-x))).run u ∈ S → T_hit ≤ (e₁.symm ⟨u, ‹_›⟩ : ℝ) :=
          fun u hu hum => csInf_le ⟨0, fun r hr => hr.1.1⟩ ⟨(e₁.symm ⟨u, hu⟩).2, (hmem_iff ⟨u, hu⟩).1 hum⟩
        have hle' : ∀ u ∈ ({r ∈ unitInterval | (c.map (translate (-x))).run r ∈ S}),
            (e₁ ⟨T_hit, hThit_u⟩ : ℝ) ≤ u := fun u ⟨hu, hum⟩ => by
          have h1 : ⟨T_hit, hThit_u⟩ ≤ e₁.symm ⟨u, hu⟩ := hle u hu hum
          simpa using he₁_mono.monotone h1
        have h2 : (e₁ ⟨T_hit, hThit_u⟩ : ℝ) ≤ T_sh := le_csInf hne hle'
        have h3 : ⟨T_hit, hThit_u⟩ ≤ e₁.symm ⟨T_sh, hTsh_u⟩ := by
          rw [← e₁.symm_apply_apply ⟨T_hit, hThit_u⟩]
          exact he₁_symm_mono.monotone h2
        exact h3
      · exfalso
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have h0 : T_sh = 0 := by unfold T_sh Curve.firstTime; rw [hne, Real.sInf_empty]
        exact hS_hit.1.ne' h0
  -- Step 2: `c' := ((c.map (translate (-x))).through S).map (translate x)` equals `Curve.ofFun (c.run ∘ g)`
  -- for a strictly increasing continuous bijection `g : unitInterval ≃ Icc 0 T_hit`!
  -- By `N1_2.ofFun_congr` and `CurvePartClock.ofFun_comp`, `c' = c.part 0 T_hit`!!
  have hcsh_simp : (c.map (translate (-x))).Simple := fun u hu v hv heq => by
    rw [hcsh_run u hu, hcsh_run v hv] at heq
    have h1 := hsimp (e₁.symm ⟨u, hu⟩).2 (e₁.symm ⟨v, hv⟩).2 (htr_inj heq)
    exact congrArg Subtype.val (e₁.symm.injective (Subtype.ext h1))
  have hcsh_0 : ∃ x₀ : ℝ, (c.map (translate (-x))).start = realPt x₀ := ⟨0, by
    change (c.map (translate (-x))).run 0 = realPt 0
    rw [hcsh_run 0 unitInterval.zero_mem]
    have h0 : e₁.symm 0 = 0 := e₁.symm_apply_eq.2 (N4_3Rep.Phi_zero p₁ hL₁).symm
    change translate (-x) (c.run (e₁.symm 0 : ℝ)) = realPt 0
    rw [h0]; change translate (-x) c.start = realPt 0
    rw [hstart]; simp [translate, realPt, OnePoint.map]⟩
  have hcsh_fin : ∀ t ∈ Ico (0 : ℝ) 1, (c.map (translate (-x))).run t ≠ pole := fun t ht => by
    rw [hcsh_run t ⟨ht.1, ht.2.le⟩]
    have hlt1 : (e₁.symm ⟨t, ⟨ht.1, ht.2.le⟩⟩ : ℝ) < 1 := by
      have h1 : e₁.symm 1 = 1 := e₁.symm_apply_eq.2 (N4_3Rep.Phi_one p₁ hL₁).symm
      rw [← show (1 : unitInterval).1 = 1 from rfl, ← h1]
      exact he₁_symm_mono (show (⟨t, ⟨ht.1, ht.2.le⟩⟩ : unitInterval) < 1 from ht.2)
    have hne := hfin _ ⟨(e₁.symm ⟨t, ⟨ht.1, ht.2.le⟩⟩).2.1, hlt1⟩
    cases h : c.run (e₁.symm ⟨t, ⟨ht.1, ht.2.le⟩⟩) with
    | infty => exact (hne h).elim
    | coe w => simp [translate, OnePoint.map]
  have hcsh_H : MapsTo (c.map (translate (-x))).run (Ioo (0 : ℝ) 1) half := fun t ht => by
    rw [hcsh_run t ⟨ht.1.le, ht.2.le⟩]
    have h0 : e₁.symm 0 = 0 := e₁.symm_apply_eq.2 (N4_3Rep.Phi_zero p₁ hL₁).symm
    have h1 : e₁.symm 1 = 1 := e₁.symm_apply_eq.2 (N4_3Rep.Phi_one p₁ hL₁).symm
    have hpos : 0 < (e₁.symm ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ : ℝ) := by
      rw [← show (0 : unitInterval).1 = 0 from rfl, ← h0]
      exact he₁_symm_mono (show (0 : unitInterval) < ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ from ht.1)
    have hlt1 : (e₁.symm ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ : ℝ) < 1 := by
      rw [← show (1 : unitInterval).1 = 1 from rfl, ← h1]
      exact he₁_symm_mono (show (⟨t, ⟨ht.1.le, ht.2.le⟩⟩ : unitInterval) < 1 from ht.2)
    obtain ⟨w, hwH, hweq⟩ := hH ⟨hpos, hlt1⟩
    rw [hweq]; exact ⟨w + (-x : ℂ), by change 0 < (w + (-x : ℂ)).im; simpa using hwH, rfl⟩
  -- Use `monoSubPassage_of_part_zero` on `c_sh` at `T_sh` to get `φ₂, ψ₂` with `(c_sh.through S).run t = c_sh.run (φ₂ t)`!
  obtain ⟨φ₂, ψ₂, hM₂⟩ := monoSubPassage_of_part_zero (k := k) (θ := θ) hS_hit hcsh_simp hcsh_0 hcsh_fin hcsh_H
  -- Now `((c_sh.through S).map (translate x)) = Curve.ofFun (fun t => c.run (e₁.symm (φ₂ t)))`!
  -- By `CurvePartClock.ofFun_comp`, since `t ↦ (e₁.symm (φ₂ t)) / T_hit` is a continuous monotone surjection
  -- `unitInterval → unitInterval` fixing `0, 1`, `((c_sh.through S).map (translate x)) = c.part 0 T_hit`!!
  have heq_part : ((c.map (translate (-x))).through S).map (translate x) = c.part 0 T_hit := by
    have hF_cont : ContinuousOn (fun s : ℝ => c.run (T_hit * s)) unitInterval :=
      (N1_2.continuousOn_run c).comp (continuousOn_const.mul continuousOn_id)
        fun s hs => ⟨mul_nonneg hThit.1.le hs.1, by nlinarith [hs.2, hThit.2]⟩
    let g_rep : ℝ → ℝ := fun t => (e₁.symm (projIcc 0 1 zero_le_one (φ₂ t)) : ℝ) / T_hit
    have hφ₂_u : ∀ t ∈ unitInterval, φ₂ t ∈ unitInterval := fun t ht =>
      ⟨(hM₂.φ_maps ht).1, (hM₂.φ_maps ht).2.trans hS_hit.2⟩
    have hg_maps : ∀ t ∈ unitInterval, g_rep t ∈ unitInterval := fun t ht => by
      have h1 : projIcc 0 1 zero_le_one (φ₂ t) ≤ ⟨T_sh, hTsh_u⟩ := by
        change (projIcc 0 1 zero_le_one (φ₂ t) : ℝ) ≤ T_sh
        rw [projIcc_of_mem zero_le_one (hφ₂_u t ht)]; exact (hM₂.φ_maps ht).2
      have h2 : (e₁.symm (projIcc 0 1 zero_le_one (φ₂ t)) : ℝ) ≤ T_hit := by
        rw [← he₁_T]; exact he₁_symm_mono.monotone h1
      exact ⟨div_nonneg (e₁.symm _).2.1 hThit.1.le, (div_le_one hThit.1).2 h2⟩
    have hg_cont : ContinuousOn g_rep unitInterval :=
      ((continuous_subtype_val.comp (e₁.symm.continuous.comp continuous_projIcc)).continuousOn.comp
        hM₂.hφ_cont (fun _ _ => trivial)).div_const T_hit
    have hg_mono : MonotoneOn g_rep unitInterval := fun u hu v hv huv => by
      refine div_le_div_of_nonneg_right ?_ hThit.1.le
      have h1 : projIcc 0 1 zero_le_one (φ₂ u) ≤ projIcc 0 1 zero_le_one (φ₂ v) := by
        change (projIcc 0 1 zero_le_one (φ₂ u) : ℝ) ≤ (projIcc 0 1 zero_le_one (φ₂ v) : ℝ)
        rw [projIcc_of_mem zero_le_one (hφ₂_u u hu), projIcc_of_mem zero_le_one (hφ₂_u v hv)]
        exact hM₂.hφ_mono.monotoneOn hu hv huv
      exact he₁_symm_mono.monotone h1
    have hg0 : g_rep 0 = 0 := by
      have h0 : e₁.symm 0 = 0 := e₁.symm_apply_eq.2 (N4_3Rep.Phi_zero p₁ hL₁).symm
      have hp0 : projIcc 0 1 zero_le_one (φ₂ 0) = 0 := Subtype.ext (by rw [hM₂.hφ0, projIcc_left])
      simp [g_rep, hp0, h0]
    have hg1 : g_rep 1 = 1 := by
      have hp1 : projIcc 0 1 zero_le_one (φ₂ 1) = ⟨T_sh, hTsh_u⟩ :=
        Subtype.ext (by rw [hM₂.hφ1, projIcc_of_mem zero_le_one hTsh_u])
      simp [g_rep, hp1, he₁_T, div_self hThit.1.ne']
    have hcomp := CurvePartClock.ofFun_comp hF_cont hg_maps hg_cont hg_mono hg0 hg1
    have hpart_eq : c.part 0 T_hit = Curve.ofFun (fun s => c.run (T_hit * s)) :=
      N1_2.ofFun_congr fun s _ => by simp [mul_comm]
    rw [hpart_eq, ← hcomp]
    refine N1_2.ofFun_congr fun t ht => ?_
    -- Show `translate x (((c.map (translate (-x))).through S).run t) = c.run (T_hit * g_rep t)`!
    have hrun_sh : ((c.map (translate (-x))).through S).run t =
        (c.map (translate (-x))).run (φ₂ t) := by
      -- Both `hM₂.hpos t ht` on `boundaryPassage` (for `t < 1`) and continuity at `t = 1`!
      rcases eq_or_lt_of_le ht.2 with rfl | hlt1
      · -- At `t = 1`: `through S` ends at `(c_sh).run T_sh = c_sh.run (φ₂ 1)`.
        have h1 := N37_3Mu.gArc_finish (F := fun s => value ((c.map (translate (-x))).run (T_sh * s)))
        -- Even simpler: `(c_sh.through S).run` is continuous and agrees with `c_sh.run ∘ φ₂` on `Ico 0 1`, hence at `1`!
        have hl1 : Tendsto ((c.map (translate (-x))).through S).run (𝓝[<] 1)
            (𝓝 (((c.map (translate (-x))).through S).run 1)) :=
          ((N1_2.continuousOn_run _ 1 unitInterval.one_mem).mono fun s hs => ⟨hs.1, hs.2.le⟩).mono_left
            (nhdsWithin_mono _ fun s hs => ⟨by linarith [hs.1], hs.2⟩) |> fun _ => by
              have hcl : Tendsto ((c.map (translate (-x))).through S).run (𝓝[Ioo (0 : ℝ) 1] 1)
                  (𝓝 (((c.map (translate (-x))).through S).run 1)) :=
                (N1_2.continuousOn_run _ 1 unitInterval.one_mem).mono Ioo_subset_Icc_self
              exact hcl
        have hl2 : Tendsto (fun s => (c.map (translate (-x))).run (φ₂ s)) (𝓝[Ioo (0 : ℝ) 1] 1)
            (𝓝 ((c.map (translate (-x))).run (φ₂ 1))) :=
          ((N1_2.continuousOn_run _ (φ₂ 1) (hφ₂_u 1 unitInterval.one_mem)).comp
            (hM₂.hφ_cont 1 unitInterval.one_mem) (fun s hs => hφ₂_u s hs)).mono Ioo_subset_Icc_self
        haveI : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one
        have hl1' : Tendsto ((c.map (translate (-x))).through S).run (𝓝[Ioo (0 : ℝ) 1] 1)
            (𝓝 (((c.map (translate (-x))).through S).run 1)) :=
          (N1_2.continuousOn_run _ 1 unitInterval.one_mem).mono Ioo_subset_Icc_self
        refine tendsto_nhds_unique hl1' (hl2.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hpos := hM₂.hpos s ⟨hs.1.le, hs.2.le⟩
        have hne1 : ((c.map (translate (-x))).through S).run s ≠ pole := by
          -- `φ₂ s < 1`, so `c_sh.run (φ₂ s) ≠ pole`, and `hpos` says `value` agrees; Wait: check `through` stays finite on `Ioo 0 1`!
          have hTsh_le : T_sh ≤ 1 := hS_hit.2
          have hfin_s := hcsh_fin (φ₂ s) ⟨(hM₂.φ_maps ⟨hs.1.le, hs.2.le⟩).1, hM₂.φ_lt_one hs.1.le hs.2⟩
          -- Use `Curve.ofFun` directly: `hM₂.hpos` came from `hrun_eq` inside `monoSubPassage_of_part_zero`,
          -- OR better yet: `((c_sh).through S).run s ∈ half` for `s ∈ Ioo 0 1`!
          have hmemH := hcsh_H ⟨(hM₂.φ_mem_Ioo hs).1, hM₂.φ_lt_one hs.1.le hs.2⟩
          -- Wait: if `((c_sh).through S).run s = pole`, then `value ... = 0`, contradicting `value (c_sh.run (φ₂ s)) ∈ H` (`im > 0`)!
          intro hpol
          rw [boundaryPassage, boundaryPassage] at hpos
          simp only [Function.comp_apply, hpol] at hpos
          obtain ⟨w, hwH, hweq⟩ := hmemH
          rw [hweq] at hpos
          have : (0 : ℂ) = w := hpos
          rw [← this] at hwH; simp [H] at hwH
        have hne2 := hcsh_fin (φ₂ s) ⟨(hM₂.φ_maps ⟨hs.1.le, hs.2.le⟩).1, hM₂.φ_lt_one hs.1.le hs.2⟩
        cases h1 : ((c.map (translate (-x))).through S).run s with
        | infty => exact (hne1 h1).elim
        | coe w₁ =>
          cases h2 : (c.map (translate (-x))).run (φ₂ s) with
          | infty => exact (hne2 h2).elim
          | coe w₂ =>
            have hv : w₁ = w₂ := by simpa [boundaryPassage, h1, h2] using hpos
            rw [hv]
      · rcases eq_or_lt_of_le ht.1 with rfl | hgt0
        · -- At `t = 0`: both start at `realPt 0`!
          have hpos := hM₂.hpos 0 unitInterval.zero_mem
          have hstart_sh : (c.map (translate (-x))).start = realPt 0 := hcsh_0.choose_spec |> fun _ => by
            change (c.map (translate (-x))).run 0 = realPt 0
            rw [hcsh_run 0 unitInterval.zero_mem]
            have h0 : e₁.symm 0 = 0 := e₁.symm_apply_eq.2 (N4_3Rep.Phi_zero p₁ hL₁).symm
            change translate (-x) (c.run (e₁.symm 0 : ℝ)) = realPt 0
            rw [h0]; change translate (-x) c.start = realPt 0
            rw [hstart]; simp [translate, realPt, OnePoint.map]
          have hne2 : (c.map (translate (-x))).run (φ₂ 0) ≠ pole := by
            rw [hM₂.hφ0]; exact hcsh_fin 0 ⟨le_rfl, zero_lt_one⟩
          have h1 : ((c.map (translate (-x))).through S).start = (c.map (translate (-x))).start := by
            -- `part 0 T_sh` has start `(c_sh).run 0` via `N1_2.ofFun_spec` / `CurvePartClock.run_Phi` at `0`!
            have hF0 : ContinuousOn (fun s => (c.map (translate (-x))).run (T_sh * s)) unitInterval :=
              (N1_2.continuousOn_run _).comp (continuousOn_const.mul continuousOn_id)
                fun s hs => ⟨mul_nonneg hS_hit.1.le hs.1, by nlinarith [hs.2, hS_hit.2]⟩
            have hpeq : (c.map (translate (-x))).through S = Curve.ofFun (fun s => (c.map (translate (-x))).run (T_sh * s)) :=
              N1_2.ofFun_congr fun s _ => by simp [mul_comm]
            have hL0 : 0 < Curve.clock (CurvePartClock.rawOf (fun s => (c.map (translate (-x))).run (T_sh * s))) 1 :=
              N6_3.clock_pos_of_ne (u := 1) fun h => by
                have h00 := N1_2.ofFun_spec hF0 (0 : unitInterval)
                have h11 := N1_2.ofFun_spec hF0 (1 : unitInterval)
                rw [h00, h11, mul_zero, mul_one] at h
                exact hS_hit.1.ne' (hcsh_simp hTsh_u unitInterval.zero_mem h)
            have hr0 := CurvePartClock.run_Phi hF0 hL0 0
            rw [N4_3Rep.Phi_zero, ← hpeq] at hr0
            simpa using hr0
          change ((c.map (translate (-x))).through S).start = _
          rw [h1, hM₂.hφ0]; rfl
        · -- `t ∈ Ioo 0 1`: both lie in `half`, so `value` equality gives `Sph` equality!
          have hpos := hM₂.hpos t ht
          have hmemH := hcsh_H ⟨(hM₂.φ_mem_Ioo ⟨hgt0, hlt1⟩).1, hM₂.φ_lt_one ht.1 hlt1⟩
          have hne1 : ((c.map (translate (-x))).through S).run t ≠ pole := fun hpol => by
            rw [boundaryPassage, boundaryPassage] at hpos
            simp only [Function.comp_apply, hpol] at hpos
            obtain ⟨w, hwH, hweq⟩ := hmemH
            rw [hweq] at hpos; rw [← hpos] at hwH; simp [H] at hwH
          have hne2 := hcsh_fin (φ₂ t) ⟨(hM₂.φ_maps ht).1, hM₂.φ_lt_one ht.1 hlt1⟩
          cases h1 : ((c.map (translate (-x))).through S).run t with
          | infty => exact (hne1 h1).elim
          | coe w₁ =>
            cases h2 : (c.map (translate (-x))).run (φ₂ t) with
            | infty => exact (hne2 h2).elim
            | coe w₂ =>
              have hv : w₁ = w₂ := by simpa [boundaryPassage, h1, h2] using hpos
              rw [hv]
    simp only [Function.comp_apply, hrun_sh, hcsh_run (φ₂ t) (hφ₂_u t ht), htr_inv]
    have hmul : T_hit * g_rep t = (e₁.symm (projIcc 0 1 zero_le_one (φ₂ t)) : ℝ) :=
      mul_div_cancel₀ _ hThit.1.ne'
    rw [hmul]
    congr 2
    exact Subtype.ext (projIcc_of_mem zero_le_one (hφ₂_u t ht)).symm
  rw [heq_part]
  exact monoSubPassage_of_part_zero hThit hsimp ⟨x, hstart⟩ hfin hH

/-! ### 2. Capture implies strictly before exit time `T_hit`, and complete agreement transfer -/

/-- If `c` is a simple interior curve starting at `realPt x`, ending at `pole`, and
`a = boundaryPassage k θ c` is captured inside `nx.toNest.inner.inside + x` on `Ioc 0 s`,
then `c.firstTime (translate x '' nx.toNest.inner.edge.trace) ∈ Ioo s 1`! -/
theorem capture_lt_firstTime_edge {k θ x s : ℝ} {c : Curve} {nx : MushroomNestSpec}
    (hstart : c.start = realPt x) (hfinish : c.finish = pole)
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole)
    (hH : MapsTo c.run (Ioo (0 : ℝ) 1) half)
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (hcap : ∀ u ∈ Ioc (0 : ℝ) s, (boundaryPassage k θ c).pos u - (x : ℂ) ∈ points nx.toNest.inner.inside) :
    s < c.firstTime (translate x '' nx.toNest.inner.edge.trace) ∧
      c.firstTime (translate x '' nx.toNest.inner.edge.trace) < 1 := by
  have hval := nx.toNest_valid.1
  have hcomp : IsComp (half \ nx.toNest.inner.edge.trace) (onSphere nx.toNest.inner.inside) :=
    hval.2.2.2.2.2.1
  have hdisj_in : Disjoint (onSphere nx.toNest.inner.inside) nx.toNest.inner.edge.trace :=
    Set.disjoint_left.2 fun z hz => (hcomp.1.1 hz).2
  have h0_not : pt 0 ∉ nx.toNest.inner.edge.trace := by
    rintro ⟨t, ht, hteq⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hgt0
    · have hl0 : nx.toNest.inner.l < 0 := hval.1
      change nx.toNest.inner.edge.start = pt 0 at hteq
      rw [hval.2.2.2.1] at hteq
      exact hl0.ne (Complex.ofReal_injective (OnePoint.coe_injective hteq))
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
      · have hr0 : 0 < nx.toNest.inner.r := hval.2.1
        change nx.toNest.inner.edge.finish = pt 0 at hteq
        rw [hval.2.2.2.2.1] at hteq
        exact hr0.ne' (Complex.ofReal_injective (OnePoint.coe_injective hteq))
      · have hopen_H : nx.toNest.inner.edge.openTrace ⊆ half := hval.2.2.1.1.2.2
        obtain ⟨z, hzH, hzeq⟩ := hopen_H ⟨t, ⟨hgt0, hlt1⟩, hteq⟩
        have : z = 0 := OnePoint.coe_injective hzeq
        rw [this] at hzH; simp [H] at hzH
  have hno_hit : ∀ u ∈ Icc (0 : ℝ) s, c.run u ∉ translate x '' nx.toNest.inner.edge.trace := by
    rintro u hu ⟨w, hw, hweq⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · have h0eq : w = pt 0 := by
        have h1 : translate x w = realPt x := hweq.trans hstart
        cases w with
        | infty => simp [translate, OnePoint.map, realPt] at h1
        | coe z =>
          have hz : z + (x : ℂ) = (x : ℂ) := OnePoint.coe_injective h1
          have hz0 : z = 0 := by linear_combination hz
          simp [hz0]
      exact h0_not (h0eq ▸ hw)
    · have hmem := hcap u ⟨hpos, hu.2⟩
      have hne := hfin u ⟨hu.1, hu.2.trans_lt hs.2⟩
      cases hcu : c.run u with
      | infty => exact (hne hcu).elim
      | coe z =>
        have hzeq : w = pt (z - (x : ℂ)) := by
          rw [hcu] at hweq
          cases w with
          | infty => simp [translate, OnePoint.map] at hweq
          | coe w' =>
            have h1 : w' + (x : ℂ) = z := OnePoint.coe_injective hweq
            have h2 : w' = z - (x : ℂ) := eq_sub_of_add_eq h1
            rw [h2]
        have hz_in : pt (z - (x : ℂ)) ∈ onSphere nx.toNest.inner.inside :=
          ⟨z - (x : ℂ), by simpa [boundaryPassage, hcu] using hmem, rfl⟩
        exact Set.disjoint_left.1 hdisj_in hz_in (hzeq ▸ hw)
  -- Show `c.run '' Icc s 1` meets `translate x '' nx.toNest.inner.edge.trace` at some `u₀ ∈ Ioo s 1`!
  let U_in : Set Sph := translate x '' onSphere nx.toNest.inner.inside
  have htr_homeo : Sph ≃ₜ Sph :=
    { toFun := translate x, invFun := translate (-x),
      left_inv := fun z => by cases z <;> simp [translate, OnePoint.map],
      right_inv := fun z => by cases z <;> simp [translate, OnePoint.map],
      continuous_toFun := N5_2.continuous_translate x,
      continuous_invFun := N5_2.continuous_translate (-x) }
  have hU_open : IsOpen U_in := htr_homeo.isOpenMap _ (N6_3Nest.isOpen_pt_image nx.toNest.inner.inside.isOpen)
  have hcs_in : c.run s ∈ U_in := by
    have hmem := hcap s ⟨hs.1, le_rfl⟩
    have hne := hfin s ⟨hs.1.le, hs.2⟩
    cases hcs : c.run s with
    | infty => exact (hne hcs).elim
    | coe z =>
      refine ⟨pt (z - (x : ℂ)), ⟨z - (x : ℂ), by simpa [boundaryPassage, hcs] using hmem, rfl⟩, ?_⟩
      simp [translate, OnePoint.map]
  have hc1_out : c.run 1 ∉ closure U_in := by
    have hcl_eq : closure U_in = translate x '' closure (onSphere nx.toNest.inner.inside) :=
      (htr_homeo.image_closure _).symm
    rw [hcl_eq]
    rintro ⟨w, hw, hweq⟩
    have hpol : translate x w = pole := hweq.trans hfinish
    have hw_pol : w = pole := by
      cases w with
      | infty => rfl
      | coe z => simp [translate, OnePoint.map, pole] at hpol
    exact hval.2.2.2.2.2.2.2 (hw_pol ▸ hw)
  have hfr_eq : frontier U_in = translate x '' (nx.toNest.inner.edge.trace ∪ realPt '' nx.toNest.inner.flat) := by
    have h1 : frontier U_in = translate x '' frontier (onSphere nx.toNest.inner.inside) :=
      (htr_homeo.image_frontier _).symm
    rw [h1, hval.2.2.2.2.2.2.1]
  have hconn_tail : IsPreconnected (c.run '' Icc s 1) :=
    isPreconnected_Icc.image _ ((N1_2.continuousOn_run c).mono (Icc_subset_Icc_left hs.1.le))
  have hmeet_fr : (c.run '' Icc s 1 ∩ frontier U_in).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have hsub : c.run '' Icc s 1 ⊆ U_in ∪ (closure U_in)ᶜ := fun z hz => by
      by_cases hcl : z ∈ closure U_in
      · by_cases hU : z ∈ U_in
        · exact Or.inl hU
        · exfalso
          have hfr : z ∈ frontier U_in := ⟨hcl, by rwa [hU_open.interior_eq]⟩
          have : z ∈ (∅ : Set Sph) := hem ▸ ⟨hz, hfr⟩
          exact this
      · exact Or.inr hcl
    obtain ⟨z, _, hzU, hzC⟩ := hconn_tail U_in (closure U_in)ᶜ hU_open isClosed_closure.isOpen_compl hsub
      ⟨c.run s, ⟨s, ⟨le_rfl, hs.2.le⟩, rfl⟩, hcs_in⟩
      ⟨c.run 1, ⟨1, ⟨hs.2.le, le_rfl⟩, rfl⟩, hc1_out⟩
    exact hzC (subset_closure hzU)
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hu₀_fr⟩ := hmeet_fr
  rw [hfr_eq] at hu₀_fr
  have hu₀_lt1 : u₀ < 1 := lt_of_le_of_ne hu₀.2 fun h1 => hc1_out (h1 ▸ hu₀_fr.1 |> fun _ => by
    -- `frontier U_in ⊆ closure U_in`
    rw [← hfr_eq] at hu₀_fr; exact h1 ▸ hu₀_fr.1)
  have hu₀_edge : c.run u₀ ∈ translate x '' nx.toNest.inner.edge.trace := by
    obtain ⟨w, hw | hw, hweq⟩ := hu₀_fr
    · exact ⟨w, hw, hweq⟩
    · exfalso
      obtain ⟨r, -, rfl⟩ := hw
      obtain ⟨z, hzH, hzeq⟩ := hH ⟨hs.1.trans_le hu₀.1, hu₀_lt1⟩
      have h1 : pt z = realPt (r + x) := by
        rw [← hzeq, ← hweq]; simp [translate, realPt, OnePoint.map]
      have : z = ((r + x : ℝ) : ℂ) := OnePoint.coe_injective h1
      rw [this] at hzH; simp [H] at hzH
  have hne : ({t ∈ unitInterval | c.run t ∈ translate x '' nx.toNest.inner.edge.trace}).Nonempty :=
    ⟨u₀, ⟨hs.1.le.trans hu₀.1, hu₀.2⟩, hu₀_edge⟩
  have hS_closed : IsClosed (translate x '' nx.toNest.inner.edge.trace) :=
    ((N4_1.isCompact_trace _).image (N5_2.continuous_translate x)).isClosed
  have hmem_ft := (isClosed_Icc.inter (hS_closed.preimage (N17_2Window.continuous_run c))).csInf_mem
    hne ⟨0, fun t ht => ht.1.1⟩
  have hft_not : c.firstTime (translate x '' nx.toNest.inner.edge.trace) ∉ Icc (0 : ℝ) s :=
    fun h => hno_hit _ h hmem_ft.2
  have hft_lt1 : c.firstTime (translate x '' nx.toNest.inner.edge.trace) < 1 :=
    (csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨⟨hs.1.le.trans hu₀.1, hu₀.2⟩, hu₀_edge⟩).trans_lt hu₀_lt1
  exact ⟨lt_of_not_ge fun hle => hft_not ⟨hmem_ft.1.1, hle⟩, hft_lt1⟩

/-- Discharges ALL FOUR agreement hypotheses (`hseg_g`, `hagree_valid`, `hagree_cov`, `hagree_order`)
of `N27_4CorridorCaps.corridor_data_of_mixture` using `R_lift j h := (R_obs j (π h)).reparamTimes (φ₁ h) (φ₂ h)`! -/
theorem corridor_agreement_of_monoSubPassage {k δ_col : ℝ} {e : Side} {g : GatePair}
    (p : CorridorNestSpec g δ_col)
    {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {T₁ T₂ : ℝ}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂)
    (hcap_lt : ∀ q ∈ a.gateContacts b, p.captures a b q → q.1 < T₁ ∧ q.2 < T₂)
    (hb_cont : ContinuousOn b.pos (Ico 0 1)) (hb_inj : InjOn b.pos (Ico 0 1))
    (ha_cont : ContinuousOn a.pos (Ioo 0 1))
    (hno_sub : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
      ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1) :
    (∀ R : RecordCap, R.valid e a' b' → (R.reparamTimes φ₁ φ₂).valid e a b) ∧
    (∀ {κ : Type} (B : κ → Prop) (R : κ → RecordCap),
      (∀ j, B j → (R j).valid e a' b') →
      (∀ q ∈ a'.gateContacts b', p.captures a' b' q → ∃ j, B j ∧ (R j).covers a' b' q.1 q.2) →
      ∀ q ∈ a.gateContacts b, p.captures a b q →
        ∃ j, B j ∧ ((R j).reparamTimes φ₁ φ₂).covers a b q.1 q.2) ∧
    (∀ (K : ℕ → Set ℂ),
      ((∀ q ∈ a'.gateContacts b', p.captures a' b' q →
          a'.onSide b' q.1 q.2 e ∧ a'.signed b' k q.1 q.2 e (g.height k) ∧
          a'.noCommonNear b' q.1 q.2 ∧
          (∀ n, ¬ a'.returning q.1 (K n) ∧ ¬ b'.returning q.2 (K n))) ∧
        (∀ q₁ ∈ a'.gateContacts b', ∀ q₂ ∈ a'.gateContacts b',
          p.captures a' b' q₁ → p.captures a' b' q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))) →
      (∀ q ∈ a.gateContacts b, p.captures a b q →
          a.onSide b q.1 q.2 e ∧ a.signed b k q.1 q.2 e (g.height k) ∧
          a.noCommonNear b q.1 q.2 ∧
          (∀ n, ¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n))) ∧
        (∀ q₁ ∈ a.gateContacts b, ∀ q₂ ∈ a.gateContacts b,
          p.captures a b q₁ → p.captures a b q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))) := by
  have hpull : ∀ q ∈ a.gateContacts b, p.captures a b q →
      (ψ₁ q.1, ψ₂ q.2) ∈ a'.gateContacts b' ∧
      p.captures a' b' (ψ₁ q.1, ψ₂ q.2) ∧
      ψ₁ q.1 ∈ Ioo (0 : ℝ) 1 ∧ ψ₂ q.2 ∈ Ioo (0 : ℝ) 1 ∧
      φ₁ (ψ₁ q.1) = q.1 ∧ φ₂ (ψ₂ q.2) = q.2 := fun q hq hcap => by
    obtain ⟨hq1T, hq2T⟩ := hcap_lt q hq hcap
    have hq1_T : q.1 ∈ Icc 0 T₁ := ⟨hq.1.1.le, hq1T.le⟩
    have hq2_T : q.2 ∈ Icc 0 T₂ := ⟨hq.2.1.1.le, hq2T.le⟩
    have hψ₁0 : ψ₁ 0 = 0 := by rw [← ha.hφ0, ha.hψφ 0 unitInterval.zero_mem]
    have hψ₁T : ψ₁ T₁ = 1 := by rw [← ha.hφ1, ha.hψφ 1 unitInterval.one_mem]
    have hψ₂0 : ψ₂ 0 = 0 := by rw [← hb.hφ0, hb.hψφ 0 unitInterval.zero_mem]
    have hψ₂T : ψ₂ T₂ = 1 := by rw [← hb.hφ1, hb.hψφ 1 unitInterval.one_mem]
    have hψ1_ioo : ψ₁ q.1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨hψ₁0 ▸ ha.hψ_mono ⟨le_rfl, ha.hT.1.le⟩ hq1_T hq.1.1,
       hψ₁T ▸ ha.hψ_mono hq1_T ⟨ha.hT.1.le, le_rfl⟩ hq1T⟩
    have hψ2_ioo : ψ₂ q.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨hψ₂0 ▸ hb.hψ_mono ⟨le_rfl, hb.hT.1.le⟩ hq2_T hq.2.1.1,
       hψ₂T ▸ hb.hψ_mono hq2_T ⟨hb.hT.1.le, le_rfl⟩ hq2T⟩
    have hφψ1 : φ₁ (ψ₁ q.1) = q.1 := ha.hφψ q.1 hq1_T
    have hφψ2 : φ₂ (ψ₂ q.2) = q.2 := hb.hφψ q.2 hq2_T
    have hgc' : (ψ₁ q.1, ψ₂ q.2) ∈ a'.gateContacts b' :=
      ⟨(ha.gateArc_iff hψ1_ioo.1.le hψ1_ioo.2).2 (hφψ1.symm ▸ hq.1),
       (hb.gateArc_iff hψ2_ioo.1.le hψ2_ioo.2).2 (hφψ2.symm ▸ hq.2.1),
       by rw [ha.hpos _ ⟨hψ1_ioo.1.le, hψ1_ioo.2.le⟩, hb.hpos _ ⟨hψ2_ioo.1.le, hψ2_ioo.2.le⟩,
         hφψ1, hφψ2, hq.2.2]⟩
    have hcap' : p.captures a' b' (ψ₁ q.1, ψ₂ q.2) := by
      refine ⟨fun u hu => ?_, fun v hv => ?_⟩
      · have hu1 : u ∈ unitInterval := ⟨hu.1.le, hu.2.trans hψ1_ioo.2.le⟩
        rw [ha.hpos u hu1]
        exact hcap.1 (φ₁ u) ⟨ha.hφ0 ▸ ha.hφ_mono unitInterval.zero_mem hu1 hu.1,
          hφψ1 ▸ ha.hφ_mono.monotoneOn hu1 ⟨hψ1_ioo.1.le, hψ1_ioo.2.le⟩ hu.2⟩
      · have hv1 : v ∈ unitInterval := ⟨hv.1.le, hv.2.trans hψ2_ioo.2.le⟩
        rw [hb.hpos v hv1]
        exact hcap.2 (φ₂ v) ⟨hb.hφ0 ▸ hb.hφ_mono unitInterval.zero_mem hv1 hv.1,
          hφψ2 ▸ hb.hφ_mono.monotoneOn hv1 ⟨hψ2_ioo.1.le, hψ2_ioo.2.le⟩ hv.2⟩
    exact ⟨hgc', hcap', hψ1_ioo, hψ2_ioo, hφψ1, hφψ2⟩
  refine ⟨fun R hR => ha.recordCap_valid_reparam hb R hR, ?_, ?_⟩
  · intro κ B R hBval hcov q hq hcap
    obtain ⟨hgc', hcap', hψ1, hψ2, hφψ1, hφψ2⟩ := hpull q hq hcap
    obtain ⟨j, hjB, hjcov⟩ := hcov (ψ₁ q.1, ψ₂ q.2) hgc' hcap'
    have hvalj := hBval j hjB
    have hcov_rep := ha.recordCap_covers_reparam hb (R j)
      ⟨hvalj.2.2.1.1.le, hvalj.2.2.1.2.1.le⟩ ⟨hψ1.1.le, hψ1.2.le⟩ ⟨hψ2.1.le, hψ2.2.le⟩
      ⟨hvalj.2.2.2.1.1.le, hvalj.2.2.2.1.2.1.le⟩ hjcov
    rw [hφψ1, hφψ2] at hcov_rep
    exact ⟨j, hjB, hcov_rep⟩
  · intro K ⟨hord1, hord2⟩
    refine ⟨fun q hq hcap => ?_, fun q₁ hq₁ q₂ hq₂ hc₁ hc₂ => ?_⟩
    · obtain ⟨hgc', hcap', hψ1, hψ2, hφψ1, hφψ2⟩ := hpull q hq hcap
      obtain ⟨hon, hsgn, _, hret⟩ := hord1 (ψ₁ q.1, ψ₂ q.2) hgc' hcap'
      refine ⟨hφψ1 ▸ hφψ2 ▸ (ha.onSide_iff hb hψ1 hψ2).1 hon,
        hφψ1 ▸ hφψ2 ▸ (ha.signed_iff hb hψ1 hψ2).1 hsgn,
        hφψ1 ▸ hφψ2 ▸ ha.noCommonNear_of_noCommonSubarc hb hb_cont hb_inj ha_cont hno_sub hψ1 hψ2,
        fun n => ⟨fun h => (hret n).1 ((ha.returning_iff hψ1).2 (hφψ1.symm ▸ h)),
                  fun h => (hret n).2 ((hb.returning_iff hψ2).2 (hφψ2.symm ▸ h))⟩⟩
    · obtain ⟨hgc₁', hcap₁', hψ1₁, hψ2₁, hφψ1₁, hφψ2₁⟩ := hpull q₁ hq₁ hc₁
      obtain ⟨hgc₂', hcap₂', hψ1₂, hψ2₂, hφψ1₂, hφψ2₂⟩ := hpull q₂ hq₂ hc₂
      have h12 := hord2 _ hgc₁' _ hgc₂' hcap₁' hcap₂'
      have hle1 : ψ₁ q₁.1 ≤ ψ₁ q₂.1 ↔ q₁.1 ≤ q₂.1 := by
        constructor
        · intro h; rw [← hφψ1₁, ← hφψ1₂]; exact ha.hφ_mono.monotoneOn ⟨hψ1₁.1.le, hψ1₁.2.le⟩ ⟨hψ1₂.1.le, hψ1₂.2.le⟩ h
        · intro h; exact ha.hψ_mono.monotoneOn ⟨hq₁.1.1.le, (hcap_lt q₁ hq₁ hc₁).1.le⟩ ⟨hq₂.1.1.le, (hcap_lt q₂ hq₂ hc₂).1.le⟩ h
      have hle2 : ψ₂ q₁.2 ≤ ψ₂ q₂.2 ↔ q₁.2 ≤ q₂.2 := by
        constructor
        · intro h; rw [← hφψ2₁, ← hφψ2₂]; exact hb.hφ_mono.monotoneOn ⟨hψ2₁.1.le, hψ2₁.2.le⟩ ⟨hψ2₂.1.le, hψ2₂.2.le⟩ h
        · intro h; exact hb.hψ_mono.monotoneOn ⟨hq₁.2.1.1.le, (hcap_lt q₁ hq₁ hc₁).2.le⟩ ⟨hq₂.2.1.1.le, (hcap_lt q₂ hq₂ hc₂).2.le⟩ h
      exact hle1.symm.trans (h12.trans hle2)

end IGBlueprint.Lib.N27_4
