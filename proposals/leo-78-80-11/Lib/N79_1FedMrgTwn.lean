import IGBlueprint.Lib.N79_1RulCalOff
import IGBlueprint.Lib.N28_2FinRuleB
import IGBlueprint.Lib.N27_1FinMatch

/-!
# `MergeStep` of node 79.1: a path with its heights on a ray is a twin of the ray

`ride_twin`: a passage `x` runs along a passage `a` of the same field and both have their flow line heights, with the same offset. Then their turns between
near times are equal, so near such a time `x` can be replaced by `a` in the local rule.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedMrg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Banked Carries SideChart)
open IGBlueprint.Lib.N66_1Fin (reoff Seat Sided)
open IGBlueprint.Lib.N28_2Fin (IsPath Twin Track Fol)

variable {k : ℝ} {G : HField} {x a : Passage} {u t r : ℝ} {σ : ℝ → ℝ}

/-- Two lifts of the arguments of the same secants. -/
theorem lifts_int {v : ℝ → ℂ} {S S' : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b) (h : liftedSecants (Ioo a b) v S) (h' : liftedSecants (Ioo a b) v S') :
    ∃ m : ℤ, ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → S' x y = S x y + m * fullTurn := by
  have hp : ((2 * a + b) / 3, (a + 2 * b) / 3) ∈ secantDomain (Ioo a b) :=
    ⟨⟨by show a < (2 * a + b) / 3; linarith, by show (2 * a + b) / 3 < b; linarith⟩,
      ⟨by show a < (a + 2 * b) / 3; linarith, by show (a + 2 * b) / 3 < b; linarith⟩, by show (2 * a + b) / 3 < (a + 2 * b) / 3; linarith⟩
  have hint : ∀ q ∈ secantDomain (Ioo a b), ∃ j : ℤ, Function.uncurry S' q - Function.uncurry S q = j * fullTurn := fun q hq =>
    N27_1Fin.argOf_diff (h'.2 q hq) (h.2 q hq)
  obtain ⟨m, hm⟩ := hint _ hp
  refine ⟨m, fun x hx y hy hxy => ?_⟩
  have h1 := N29_1.connected_turn_constant (N27_5.convex_secantDomain_Ioo a b).isPreconnected (h'.1.sub h.1) hint
    (x := (x, y)) (y := _) ⟨hx, hy, hxy⟩ hp
  have h2 : S' x y - S x y = m * fullTurn := h1.trans hm
  linarith

/-- **A ride with the right heights is a twin.** -/
theorem ride_twin (hχ : 0 < chi k) (px : IsPath x) (pa : IsPath a) (ho : x.offset = a.offset) (hr : r ∈ Ioo u t) (hI : Icc u t ⊆ x.I)
    (hF : Fol x.pos a.pos u t σ) (hm : MapsTo σ (Icc u t) a.I) (hH : x.pos r ∈ H) (hb : Banked k G x r) (hs : Seat k G a (σ r)) :
    Twin x a r (σ r) := by
  have hut : u < t := hr.1.trans hr.2
  have hN : Icc u t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  obtain ⟨d, hd, -, -, -, hda⟩ := pa.arc (σ r) (hm (Ioo_subset_Icc_self hr))
  obtain ⟨d', hd', -, hcx, -, hdx⟩ := px.arc r (hI (Ioo_subset_Icc_self hr))
  have hcσ : ContinuousAt σ r := hF.cont.continuousAt hN
  have hNx : Icc (r - d') (r + d') ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (Ioo_mem_nhds hr.1 hr.2) hNx)
    (inter_mem (hcσ (Icc_mem_nhds (show σ r - d < σ r by linarith) (show σ r < σ r + d by linarith)))
      ((hcx.continuousAt hNx) (hWin.isOpen.mem_nhds (show x.pos r ∈ points hWin from hH)))))
  rw [Real.ball_eq_Ioo] at hball
  have hsub : Ioo (r - ε) (r + ε) ⊆ Icc u t := fun s hs => Ioo_subset_Icc_self (hball hs).1.1
  have hrI : r ∈ Ioo (r - ε) (r + ε) := ⟨by linarith, by linarith⟩
  have hN' : Ioo (r - ε) (r + ε) ∈ 𝓝 r := Ioo_mem_nhds hrI.1 hrI.2
  have s1 : liftedSecants (Ioo (r - ε) (r + ε)) x.pos x.arg := N27_5.liftedSecants_mono (fun s hs => (hball hs).1.2) hdx
  have s2 : liftedSecants (Ioo (r - ε) (r + ε)) x.pos fun p q => a.arg (σ p) (σ q) := by
    have hm' : ∀ q ∈ secantDomain (Ioo (r - ε) (r + ε)), (σ q.1, σ q.2) ∈ secantDomain (Icc (σ r - d) (σ r + d)) := fun q hq =>
      ⟨(hball hq.1).2.1, (hball hq.2.1).2.1, hF.mono (hsub hq.1) (hsub hq.2.1) hq.2.2⟩
    have hf : ContinuousOn σ (Ioo (r - ε) (r + ε)) := hF.cont.mono hsub
    refine ⟨hda.1.comp (f := fun q : ℝ × ℝ => (σ q.1, σ q.2)) ((hf.comp continuousOn_fst fun q hq => hq.1).prodMk
      (hf.comp continuousOn_snd fun q hq => hq.2.1)) hm', fun q hq => ?_⟩
    have := hda.2 _ (hm' q hq)
    rw [← hF.pos _ (hsub hq.1), ← hF.pos _ (hsub hq.2.1)]
    exact this
  obtain ⟨m, hm1⟩ := lifts_int (by linarith) s2 s1
  have hm0 : m = 0 := by
    have hs' := hs.self_of_nhds
    have C : ∀ W : Window, (∀ y ∈ Ioo (r - ε) (r + ε), x.pos y ∈ points W) →
        Carries k 0 (points W) id (fun _ _ => 0) (reoff x (x.offset - chi k * (m * fullTurn))) a (Ioo (r - ε) (r + ε)) σ := fun W hW => by
      refine ⟨fun y hy => hI (hsub hy), fun y hy => hm (hsub hy), fun y hy y' hy' h => hF.mono (hsub hy) (hsub hy') h,
        hF.cont.mono hsub, fun y hy => ⟨by rw [hF.pos y (hsub hy)]; exact hW y hy, hF.pos y (hsub hy)⟩, fun y hy y' hy' h => ?_⟩
      show x.offset - chi k * (m * fullTurn) + 0 + chi k * x.arg y y' = a.offset + chi k * (a.arg (σ y) (σ y') + 0)
      rw [hm1 y hy y' hy' h, ho]; ring
    have b1 := N79_1RulCal.banked_ride (O := hWin) (W := hWin) (U := hWin) (g := G) (h := G) le_rfl le_rfl (by rw [N25_2Pin.shift_zero])
      (C hWin fun y hy => (hball hy).2.2) hN' hs'.1
    have hsd := N79_1RulCal.sided_ride (C ⊤ fun _ _ => trivial) hN' (hs'.2.up (subset_univ _))
    have e := N79_1RulCal.off_eq (W := hWin) le_rfl le_rfl rfl (c := reoff x (x.offset - chi k * (m * fullTurn))) (o := x.offset) hH hb b1 hsd
    have hT : fullTurn ≠ 0 := Real.two_pi_pos.ne'
    have h2 : chi k * (m * fullTurn) = 0 := by linarith
    have h3 : (m : ℝ) = 0 := ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hχ.ne')).resolve_right hT)
    exact_mod_cast h3
  have hI' : Icc (r - ε / 2) (r + ε / 2) ⊆ Ioo (r - ε) (r + ε) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have T : Track x a k (r - ε / 2) (r + ε / 2) σ := by
    refine ⟨hF.cont.mono (hI'.trans hsub), hF.mono.mono (hI'.trans hsub), fun s hs => hF.pos s (hsub (hI' hs)), fun s hs => Eventually.of_forall ?_⟩
    intro z h1 h2 h3
    show x.offset + chi k * x.arg z.1 z.2 = a.offset + chi k * a.arg (σ z.1) (σ z.2)
    rw [hm1 _ (hI' h1) _ (hI' h2) h3, hm0, ho]; simp
  exact Twin.ofInterior hχ.ne' T ho ⟨by linarith, by linarith⟩ px pa (hI'.trans (hsub.trans hI)) fun s hs => hm (hsub (hI' hs))

/-- A simple path with lifted secants. -/
theorem path_of {p : ℝ → ℂ} {S : ℝ → ℝ → ℝ} {u t o : ℝ} (hc : ContinuousOn p (Ioo u t)) (h : liftedSecants (Ioo u t) p S) :
    IsPath ⟨Ioo u t, p, S, o⟩ := by
  refine ⟨ordConnected_Ioo, fun s hs => ?_⟩
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 isOpen_Ioo s hs
  rw [Real.ball_eq_Ioo] at h1
  have h2 : Icc (s - ε / 2) (s + ε / 2) ⊆ Ioo u t := fun y hy => h1 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨ε / 2, by linarith, h2, hc.mono h2, fun y hy y' hy' e => ?_, N27_5.liftedSecants_mono h2 h⟩
  rcases lt_trichotomy y y' with h3 | h3 | h3
  · exact absurd (sub_eq_zero.2 e.symm) (h.2 (y, y') ⟨h2 hy, h2 hy', h3⟩).1
  · exact h3
  · exact absurd (sub_eq_zero.2 e) (h.2 (y', y) ⟨h2 hy', h2 hy, h3⟩).1

/-- The heights are read on a part of the times. -/
theorem banked_cut {J : Set ℝ} {o : ℝ} (hJ : J ⊆ x.I) (ho : x.offset = o) (hb : Banked k G x r) : Banked k G ⟨J, x.pos, x.arg, o⟩ r := by
  subst ho
  intro s ρ Φ L α τ S hΦ
  exact hb s ρ Φ L α τ ⟨S.pos, S.cont, S.inj, S.diff, S.pair, S.diag, S.at_, S.time, S.mono, fun y hy => ⟨hJ (S.mem y hy).1, (S.mem y hy).2⟩⟩ hΦ

end IGBlueprint.Lib.N79_1FedMrg
