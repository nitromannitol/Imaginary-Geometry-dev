import IGBlueprint.Lib.N53_1FinPrsDet
import IGBlueprint.Lib.N36_2FinReaDsk
import IGBlueprint.Lib.N29_11FinStop

/-!
# Node 53.1: short rays which run together go on together, for almost every half-plane field

`to_half'`: a property of the field on a window which holds almost surely in the plane, and which does not change under the period, holds almost surely in the
half-plane; no measurability is asked. `pers_ae`: the property `Pers` for the curves of a dense list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang codeO_congr ae_codeO stp_prefix restrict_two inside_sup)
open IGBlueprint.Lib.N43_1Fin (Basis Pair codeO)
open IGBlueprint.Lib.N28_4Fin (plaw sd good ln Nice)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)

/-- **From the plane to the half-plane**, for any property. -/
theorem to_half' {k : ℝ} (hk : flowing k) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {V : Window} (hV : insideCompactly V hWin)
    (hne : (points V).Nonempty) {Q : Fld V → Prop} (hc : ∀ h h', fieldCongr (sd k).r h h' → (Q h ↔ Q h')) (h : ∀ᵐ g ∂plaw (sd k), Q (restrictField V g)) :
    ∀ᵐ g ∂gffLaw hWin m, Q (restrictField V g) := by
  have hV' : V ≤ hWin := subset_closure.trans hV.2
  have := N28_4Fin.isProb_plaw (good hk)
  have h1 : ∀ᵐ g ∂plaw (sd k), Q (N29_8Prop.pfp (sd k) V g) :=
    h.mono fun g hg => (hc _ _ (N29_8Prop.pfp_rel (good hk) hne g)).1 hg
  have h2 := N29_11Fin.ae_map_of_ae (N29_8Prop.measurable_pfp (good hk) hne le_top) h1
  have h3 := (N29_8Prop.pfp_ac (good hk) N43_1Fin.half_greenian.1 hm hV hne).ae_le h2
  exact (ae_of_ae_map (N29_8Prop.measurable_pfp (good hk) hne hV').aemeasurable h3).mono fun g hg =>
    (hc _ _ (N29_8Prop.pfp_rel (good hk) hne g)).2 hg

/-- Two codes with one angle go on together. -/
theorem prs_ae {k : ℝ} (hk : flowing k) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {x x' : ℂ} {w w' : Window × Window}
    (p : Pair (points hWin) w) (p' : Pair (points hWin) w') (hx : x ∈ points w.1) (hx' : x' ∈ points w'.1) (θ : ℝ) :
    ∀ᵐ g ∂gffLaw hWin m, Prsi (codeO (sd k) x (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g)) (codeO (sd k) x' (θ * (sd k).σ) w'.1 w'.2 (restrictField w'.2 g)) := by
  have hV := inside_sup (p.inside subset_rfl) (p'.inside subset_rfl)
  set V := w.2 ⊔ w'.2 with hVd
  have hV' : V ≤ hWin := subset_closure.trans hV.2
  have s1 : w.2 ≤ V := le_sup_left
  have s2 : w'.2 ≤ V := le_sup_right
  have h1 := to_half' hk hm hV ⟨x, s1 (subset_closure.trans p.ins.2 hx)⟩
    (Q := fun h => Prsi (codeO (sd k) x (θ * (sd k).σ) w.1 w.2 (restrictField w.2 h)) (codeO (sd k) x' (θ * (sd k).σ) w'.1 w'.2 (restrictField w'.2 h)))
    (fun h h' H => by rw [codeO_congr (N29_12Fin.fc_restrict s1 H), codeO_congr (N29_12Fin.fc_restrict s2 H)]) (by
      obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
      have hG := (N28_4Fin.graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).1
      have pu := p.mono (subset_univ _); have pu' := p'.mono (subset_univ _)
      filter_upwards [ae_codeO (θ := θ) hk hF pu hx, ae_codeO (θ := θ) hk hF pu' hx', N28_4Fin.ae_ray hk hF θ x, N28_4Fin.ae_ray hk hF θ x',
        N28_4Fin.ae_contact N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk hG hF θ x x'] with g a1 a2 a3 a4 a5
      rw [restrict_two s1 le_top, restrict_two s2 le_top, a1, a2]
      exact pers_of (a3.ridge x) (a4.ridge x') (fun a b hab => (a5 a b hab).1) (stp_prefix a3 p.ins.1) (stp_prefix a4 p'.ins.1))
  filter_upwards [h1] with g hg
  rwa [restrict_two s1 hV', restrict_two s2 hV'] at hg

/-- **Two curves of the list which run together go on together.** -/
theorem pers_ae {K : ℝ} (hK : narrow K) {ι : Type} [Countable ι] {q : ℕ → ℂ} {w : ι → Window × Window} (hw : Basis (points hWin) w) {m : ℂ → ℝ}
    (hm : Harmonic (points hWin) m) : ∀ᵐ h ∂gffLaw hWin m, ∀ e, Pers K q w h e := by
  have h1 : ∀ᵐ h ∂gffLaw hWin m, ∀ (e : Side) (p p' : Ix q w), Prsi (cds (dual K) (ang e) q w h p) (cds (dual K) (ang e) q w h p') :=
    ae_all_iff.2 fun e => ae_all_iff.2 fun p => ae_all_iff.2 fun p' => prs_ae (⟨N15_1.dual_pos hK.1, N15_1.dual_lt_four hK.1⟩) hm (hw.pair p.1.2) (hw.pair p'.1.2) p.2 p'.2 (ang e)
  filter_upwards [h1] with h hh e p p' a m σ h1 h2 h3 h4 h5 h6 using hh e p p' a m σ h1 h2 h3 h4 h5 h6

end IGBlueprint.Lib.N53_1Fin
