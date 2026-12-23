import IGBlueprint.Lib.N34_4AllContacts
import IGBlueprint.Lib.N34_4Gauge
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N28_4FinFresh
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N29_11FinContact
import IGBlueprint.Lib.N29_11Towers
import IGBlueprint.Lib.N31_7FinFork

/-! Node 34.4: the meeting rule between the two wall rays from `z` (receivers) and the ray from
`w` (incoming), at every common point, with one lift of the ray from `w` for both walls.

The rule holds at the fresh contacts of canonical lines (`ae_fresh_local2`). Every time of a line is
followed by a fresh time of a line from a nearby seed at the same angle (node 28.2, group L's
`ae_twin`; below `8/3` the lines are simple and serve themselves), so `all_contacts` gives the rule
at every contact of the two canonical lines, with the lift index zero on both. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N28_4 (Tame)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

private theorem index_zero_offset (z : ℂ) (X : Ray) (k θ : ℝ) :
    (Passage.ray ⊤ z X k θ).offset = -θ * chi k := by
  change -θ * chi k - ((0 : ℤ) : ℝ) * (sd k).r = _
  push_cast; ring

/-- The rule at the fresh contacts of the canonical passages from two seeds. -/
private theorem ae_fresh_rule_pair (h27 : N28_4Fin.Frozen27_5) (hk : flowing k) (hF : PlaneVersion (sd k) F)
    (θ φ : ℝ) {u v : ℂ} {S T : PlaneField → Ray}
    (hS : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) u θ id S)
    (hS' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ u h).addIndex j).sequence)
    (hT : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) v φ id T)
    (hT' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, T h = ((ray F φ v h).addIndex j).sequence) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, Fr (ln F θ u h) s → Fr (ln F φ v h) t →
      ln F θ u h s = ln F φ v h t →
      RuleClauses k (Passage.fromRay ⊤ u (S h) (sd k) θ 0)
        (Passage.fromRay ⊤ v (T h) (sd k) φ 0) s t := by
  filter_upwards [N29_11Fin.ae_fresh_local2 h27 hk hF θ φ hS hS' hT hT', hS', hT',
    ae_ray hk hF θ u, ae_ray hk hF φ v] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy s t hs ht hst
  have hpa : (Passage.fromRay ⊤ u (S h) (sd k) θ 0).pos = ln F θ u h := by
    rw [hi]; exact funext fun r => hx.pos_eq r
  have hpb : (Passage.fromRay ⊤ v (T h) (sd k) φ 0).pos = ln F φ v h := by
    rw [hj]; exact funext fun r => hy.pos_eq r
  have hfr : (Passage.fromRay ⊤ u (S h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ v (T h) (sd k) φ 0) s t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hi]; exact hx.fresh_iff.2 hs
    · rw [hj]; exact hy.fresh_iff.2 ht
    · rw [hpa, hpb]; exact hst
  obtain ⟨O, H, hrule⟩ := h1 s t hfr
  exact ⟨hrule.1, fun hn => (hrule.2.1 hn).2⟩

/-- The seeds of the helping family: the point itself and a dense sequence about it. -/
private def seedAt (z : ℂ) : Option ℕ → ℂ := fun i =>
  i.elim z fun n => TopologicalSpace.denseSeq ℂ n + z

/-- The canonical passage from a point with its helping family. -/
private theorem ae_family (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∃ S : Option ℕ → PlaneField → Ray,
      (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (seedAt z i) θ id (S i)) ∧
      (∀ i, ∀ᵐ h ∂plaw (sd k),
        ∃ j : ℤ, S i h = ((ray F θ (seedAt z i) h).addIndex j).sequence) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Ray),
        HasLawOn P h (plaw (sd k)) → RaySample (.plane (sd k).r) (sd k) P z θ h γ →
        ∀ᵐ x ∂P, γ x = S none (h x)) ∧
      ∀ᵐ h ∂plaw (sd k),
        (∀ i, (Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0).pos = ln F θ (seedAt z i) h) ∧
        Helped k none (fun i => Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0)
          (fun i s => Fr (ln F θ (seedAt z i) h) s) := by
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (fun H : PlaneField => H) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hid' : HasLawOn (plaw (sd k)) (fun H : PlaneField => H) (plaw (sd k)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  choose S _ hS hA using fun i => exists_sample (good hk) hF (seedAt z i) θ
  have hS' : ∀ i, ∀ᵐ h ∂plaw (sd k),
      ∃ j : ℤ, S i h = ((ray F θ (seedAt z i) h).addIndex j).sequence := fun i =>
    sample_ray hk hF (h := fun H => H) hid' (hS i)
  refine ⟨S, hS, hS', fun Ω _ P h γ hh hγ => sample_eq hF (hA none) hh hγ, ?_⟩
  have tame : ∀ᵐ h ∂plaw (sd k), ∀ i,
      Tame (Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0) := ae_all_iff.2 fun i =>
    N29_11.ae_tame (b := Background.plane (sd k).r) (P := plaw (sd k)) (h := fun H => H) hk
      (fits_plane hk) rfl hprob hid (hS i)
  have nice : ∀ᵐ h ∂plaw (sd k), ∀ i, Nice (ray F θ (seedAt z i) h) :=
    ae_all_iff.2 fun i => ae_ray hk hF θ (seedAt z i)
  have eq : ∀ᵐ h ∂plaw (sd k), ∀ i,
      ∃ j : ℤ, S i h = ((ray F θ (seedAt z i) h).addIndex j).sequence := ae_all_iff.2 hS'
  have rules := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    ae_fresh_rule_pair h27 hk hF θ θ (hS i) (hS' i) (hS j) (hS' j)
  have germ : ∀ᵐ h ∂plaw (sd k), ∀ s, ∃ i u, Fr (ln F θ (seedAt z i) h) u ∧
      Germ (ln F θ z h) (ln F θ (seedAt z i) h) s u := by
    rcases le_or_gt k (8/3) with hk' | hk'
    · filter_upwards [ae_injective hk hk' hF θ z, ae_ray hk hF θ z] with h h2 h4 s
      exact ⟨none, s, fr_of_ridge (h4.ridge z) (h4.ne_seed s) fun r hr he => hr.ne (h2 he),
        1, one_pos, id, rfl,
        ⟨continuousOn_id, strictMonoOn_id, fun r _ => rfl⟩⟩
    · have hc : (sd k).ρ < avoid (sd k).q := by
        rw [rho_flow]
        show 2 - k < k / 2 - 2
        linarith
      have hG := (graph28_3 h27 h28 hk).1
      have hrep := (h28 (sd k) (good hk) hk.2 hc).1
      filter_upwards [ae_twin hk hG hF hrep θ (TopologicalSpace.denseRange_denseSeq ℂ) z]
        with h h2 s
      obtain ⟨i, u, hu, gu⟩ := h2 s
      exact ⟨some i, u, hu, gu⟩
  filter_upwards [tame, nice, eq, rules, germ] with h ta ni eq ru ge
  have hpos : ∀ i, (Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0).pos =
      ln F θ (seedAt z i) h := fun i => by
    obtain ⟨j, hj⟩ := eq i
    rw [hj]; exact funext fun r => (ni i).pos_eq r
  refine ⟨hpos, ?_⟩
  constructor
  · exact ta
  · intro i j
    rw [show (Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0).offset = -θ * chi k from
        index_zero_offset _ _ _ _,
      show (Passage.fromRay ⊤ (seedAt z j) (S j h) (sd k) θ 0).offset = -θ * chi k from
        index_zero_offset _ _ _ _]
  · intro i s hs
    have R := (ni i).ridge (seedAt z i)
    obtain ⟨d, hd, -, hi⟩ := R.arc s
    exact fresh_open R.cont ⟨d, hd, hi⟩ hs
  · have R := (ni none).ridge (seedAt z none)
    exact fresh_exists R.cont R.bot ((ni none).ne_seed 0)
  · intro i j s t hs ht hst hsame
    rw [hpos i, hpos j] at hst
    exact ((ru i j s t hs ht hst).1 hsame).1
  · intro s
    obtain ⟨i, u, hu, e, he, σ, rfl, fσ⟩ := ge s
    refine ⟨i, σ s, hu, e, he, σ, rfl, fσ.cont, fσ.mono, fun r hr => ?_⟩
    rw [hpos i, hpos none]
    exact fσ.pos r hr

/-- **At every common point the rule holds with each wall ray as receiver and one lift of the ray
from `w` as incoming.** -/
theorem every_meeting_of (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) {Ω : Type} [MeasurableSpace Ω]
    (k θ θ' φ : ℝ) (hk : flowing k) (b : Background) (hu : b.U = ⊤)
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U)
    (hfit : b.fits (.flow k 0 0)) (hh : HasLawOn P h b.law) (z w : ℂ) (X X' Y : Ω → Ray)
    (hX : RaySample b (.flow k 0 0) P z θ h X) (hX' : RaySample b (.flow k 0 0) P z θ' h X')
    (hY : RaySample b (.flow k 0 0) P w φ h Y) :
    ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U w) (Y x) s →
      (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ z →
      (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ w →
      ∃ m : ℤ,
        (∀ t, Ray.live (around b.U z) (X x) t →
          (Passage.fromRay b.U z (X x) (.flow k 0 0) θ 0).pos t =
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
          ∀ n : ℤ, RuleClauses k (Passage.fromRay b.U z (X x) (.flow k 0 0) θ n)
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m) t s) ∧
        (∀ t, Ray.live (around b.U z) (X' x) t →
          (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' 0).pos t =
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
          ∀ n : ℤ, RuleClauses k (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' n)
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m) t s) := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  have tX := N29_11.ae_tame hk hfit hu inferInstance hh hX
  have tX' := N29_11.ae_tame hk hfit hu inferInstance hh hX'
  have tY := N29_11.ae_tame hk hfit hu inferInstance hh hY
  rcases N25_1Fin.bg_cases hfit with ⟨h1, -⟩ | ⟨-, rfl⟩
  · exact absurd hu h1
  have hh' : P.map h = plaw (sd k) := hh.2
  have hl : HasLawOn P h (plaw (sd k)) := ⟨hh.1, hh'⟩
  obtain ⟨S, hS, hS', eS, fS⟩ := ae_family h27 h28 hk hF θ z
  obtain ⟨S₂, hU, hU', eU, fU⟩ := ae_family h27 h28 hk hF θ' z
  obtain ⟨T, hT, hT', eT, fT⟩ := ae_family h27 h28 hk hF φ w
  have c1 := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    ae_fresh_rule_pair h27 hk hF θ φ (hS i) (hS' i) (hT j) (hT' j)
  have c2 := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    ae_fresh_rule_pair h27 hk hF θ' φ (hU i) (hU' i) (hT j) (hT' j)
  rw [← hh'] at fS fU fT c1 c2
  replace fS := ae_of_ae_map hh.1 fS
  replace fU := ae_of_ae_map hh.1 fU
  replace fT := ae_of_ae_map hh.1 fT
  replace c1 := ae_of_ae_map hh.1 c1
  replace c2 := ae_of_ae_map hh.1 c2
  filter_upwards [fS, fU, fT, c1, c2, eS Ω P h X hl hX, eU Ω P h X' hl hX', eT Ω P h Y hl hY,
    tX, tX', tY] with x ⟨pa, A⟩ ⟨pa', A'⟩ ⟨pb, B⟩ c1 c2 eX eX' eY ta ta' tb s _ _ _
  rw [eX] at ta ⊢
  rw [eX'] at ta' ⊢
  rw [eY] at tb ⊢
  have hk0 : chi k ≠ 0 := (chi_pos_of_lt hk.1 hk.2).ne'
  refine ⟨0, fun t _ ht n => ?_, fun t _ ht n => ?_⟩
  · have base := all_contacts hk0 A B (fun i j s t hs ht hst => by
      rw [pa i, pb j] at hst
      exact c1 i j s t hs ht hst) t s ht
    exact rule_gauge (θ := φ) (φ := θ) hk.1 ⊤ ⊤ w z (S none (h x)) (T none (h x)) n 0 0 0 t s
      ta tb base
  · have base := all_contacts hk0 A' B (fun i j s t hs ht hst => by
      rw [pa' i, pb j] at hst
      exact c2 i j s t hs ht hst) t s ht
    exact rule_gauge (θ := φ) (φ := θ') hk.1 ⊤ ⊤ w z (S₂ none (h x)) (T none (h x)) n 0 0 0 t s
      ta' tb base

/-- The same, nodes 27.5 and 28.2 being proved. -/
theorem every_meeting {Ω : Type} [MeasurableSpace Ω]
    (k θ θ' φ : ℝ) (hk : flowing k) (b : Background) (hu : b.U = ⊤)
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U)
    (hfit : b.fits (.flow k 0 0)) (hh : HasLawOn P h b.law) (z w : ℂ) (X X' Y : Ω → Ray)
    (hX : RaySample b (.flow k 0 0) P z θ h X) (hX' : RaySample b (.flow k 0 0) P z θ' h X')
    (hY : RaySample b (.flow k 0 0) P w φ h Y) :
    ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U w) (Y x) s →
      (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ z →
      (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ w →
      ∃ m : ℤ,
        (∀ t, Ray.live (around b.U z) (X x) t →
          (Passage.fromRay b.U z (X x) (.flow k 0 0) θ 0).pos t =
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
          ∀ n : ℤ, RuleClauses k (Passage.fromRay b.U z (X x) (.flow k 0 0) θ n)
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m) t s) ∧
        (∀ t, Ray.live (around b.U z) (X' x) t →
          (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' 0).pos t =
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
          ∀ n : ℤ, RuleClauses k (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' n)
            (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m) t s) :=
  every_meeting_of (@IGBlueprint.n27_5) (@IGBlueprint.n28_2) k θ θ' φ hk b hu P h hfit hh z w X X' Y hX hX' hY

end IGBlueprint.Lib.N34_4
