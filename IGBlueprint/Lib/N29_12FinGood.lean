import IGBlueprint.Lib.N29_12FinCov
import IGBlueprint.Lib.N29_12FinLoc
import IGBlueprint.Lib.N28_2FinAtlas
import IGBlueprint.Lib.N28_2FinOne

/-!
# Node 29.12: good plane fields and their use for a conic field on a disc

`Gd`: the deterministic properties of one plane field which are used for the regular ray (angle `φ`,
seeds the rational points and one more point). `ae_lift`: almost surely, on every rational disc away
from the cone and for every logarithm, the regular field of a conic background is, up to the
period, the restriction of a plane field with any given almost sure property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

/-- The seeds: a given point and the rational points. -/
def sk (w : ℂ) : ℕ → ℂ := fun i => Nat.casesOn i w rs

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {φ : ℝ} {w : ℂ}

/-- One good plane field. -/
structure Gd (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (φ : ℝ)
    (w : ℂ) (g : PlaneField) : Prop where
  rd : ∀ i, Rd hk hG F φ (sk w i) g
  cr : ∀ i j s t, ln F φ (sk w i) g s = ln F φ (sk w j) g t →
    CR (ln F φ (sk w i) g) (ln F φ (sk w j) g) s t
  cov : ∀ i s, ∀ ε > 0, ∃ j u u', u < u' ∧ Fr (ln F φ (rs j) g) u ∧
    Germ (ln F φ (sk w i) g) (ln F φ (rs j) g) s u ∧
    ln F φ (rs j) g '' Iic u' ⊆ Metric.ball (ln F φ (sk w i) g s) ε

theorem ae_gd (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) (hk : flowing k)
    (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (φ : ℝ) (w : ℂ) :
    ∀ᵐ g ∂plaw (sd k), Gd hk hG F φ w g := by
  have h1 : ∀ᵐ g ∂plaw (sd k), ∀ i, Rd hk hG F φ (sk w i) g :=
    ae_all_iff.2 fun i => ae_rd hk hG hF φ _
  have h2 : ∀ᵐ g ∂plaw (sd k), ∀ i j, ∀ s t, ln F φ (sk w i) g s = ln F φ (sk w j) g t →
      CR (ln F φ (sk w i) g) (ln F φ (sk w j) g) s t ∧
        (k ≤ 8/3 → Co (ln F φ (sk w i) g) (ln F φ (sk w j) g) s t) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_contact h27 h28 hk hG hF φ _ _
  have h3 := ae_all_iff.2 fun i => ae_cover h273 h28 hk hG hF φ (sk w i)
  filter_upwards [h1, h2, h3] with g g1 g2 g3
  exact ⟨g1, fun i j s t h => (g2 i j s t h).1, g3⟩

/-! ### Discs with a logarithm -/

/-- A rational disc and a number for the logarithm. -/
structure Lab where
  q : ℚ × ℚ
  ρ : ℚ
  N : ℤ

namespace Lab

def win (L : Lab) : Window := ballWin (ratC L.q) L.ρ
def sh (L : Lab) : Sheet := discSheet 0 (ratC L.q) L.N

/-- The closed disc lies in the domain and does not contain the cone. -/
def ok (L : Lab) (U : Window) : Prop :=
  0 < (L.ρ : ℝ) ∧ Metric.closedBall (ratC L.q) L.ρ ⊆ points U \ {0}

theorem points_win (L : Lab) : points L.win = Metric.ball (ratC L.q) L.ρ := points_ball _ _

variable {L : Lab} {U : Window}

theorem ok.pos (h : L.ok U) : 0 < (L.ρ : ℝ) := h.1

theorem ok.le (h : L.ok U) : L.win ≤ U := by
  show points L.win ⊆ points U
  rw [points_win]
  exact Metric.ball_subset_closedBall.trans (h.2.trans sdiff_subset)

theorem ok.notMem (h : L.ok U) : (0 : ℂ) ∉ Metric.ball (ratC L.q) L.ρ := fun h0 =>
  (h.2 (Metric.ball_subset_closedBall h0)).2 rfl

theorem ok.over (h : L.ok U) : L.sh.over L.win := discSheet_over h.1 h.notMem L.N

theorem ok.ne (h : L.ok U) : (points L.win).Nonempty := by
  rw [points_win]; exact Metric.nonempty_ball.2 h.1

/-- A larger disc. -/
theorem ok.wider (h : L.ok U) : ∃ ρ' : ℝ, (L.ρ : ℝ) < ρ' ∧
    Metric.closedBall (ratC L.q) ρ' ⊆ points U \ {0} := by
  have hO : IsOpen (points U \ {0}) := U.isOpen.sdiff isClosed_singleton
  obtain ⟨δ, hδ, h1⟩ := (isCompact_closedBall (ratC L.q) (L.ρ : ℝ)).exists_thickening_subset_open hO h.2
  refine ⟨L.ρ + δ / 2, by linarith, fun u hu => h1 ?_⟩
  rw [thickening_closedBall hδ h.1.le]
  rw [Metric.mem_closedBall] at hu
  rw [Metric.mem_ball]; linarith

end Lab

instance : Countable Lab :=
  Function.Injective.countable (f := fun L : Lab => (L.q, L.ρ, L.N)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl

theorem pf_congr (hk : flowing k) {U O : Window} (hne : (points O).Nonempty) (h : Fld U) :
    fieldCongr (sd k).r (restrictField O h) (pf k O h) := by
  have hr := N21_2.seed_r_pos (good hk)
  have : Fact (points O).Nonempty := ⟨hne⟩
  have h1 : pf k O h = _ := N21_2Fin.rep_reduce hr (restrictField O h)
  rw [h1]; exact N21_2Fin.canon_rel _ _

/-- The conic field on the sheet of a disc is there the field `g`, up to the period. -/
def Fits (k : ℝ) (p : Seed) {U : Window} (h : Fld U) (L : Lab) (g : PlaneField) : Prop :=
  fieldCongr (sd k).r (L.sh.field L.win p h) (restrictField L.win g)

/-- **Every disc carries a good plane field.** -/
theorem ae_lift (hk : flowing k) {b : Background} {p : Seed} (hp : p.good) (hb : b.fits p)
    {Q : PlaneField → Prop} (hQ : ∀ᵐ g ∂plaw (sd k), Q g) :
    ∀ᵐ h ∂b.law, ∀ L : Lab, L.ok b.U → ∃ g, Q g ∧ Fits k p h L g := by
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L.ok b.U
  swap
  · exact ae_of_all _ fun _ h => absurd h hL
  obtain ⟨ρ', hρ, hsub⟩ := hL.wider
  have hρ0 : 0 < ρ' := hL.1.trans hρ
  set W := ballWin (ratC L.q) ρ' with hWd
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC L.q) hρ0
  have hWU : W ≤ b.U := by
    show points W ⊆ points b.U
    rw [hWd, points_ball]
    exact Metric.ball_subset_closedBall.trans (hsub.trans sdiff_subset)
  have hin : insideCompactly L.win W := inside_disc hρ
  have hLW : L.win ≤ W := subset_closure.trans hin.2
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC L.q) ρ' := fun h0 =>
    (hsub (Metric.ball_subset_closedBall h0)).2 rfl
  let q : Fld L.win → Prop := fun H => ∃ g, Q g ∧ fieldCongr (sd k).r H (restrictField L.win g)
  have h1 : ∀ᵐ h ∂plaw (sd k), q (pf k L.win h) :=
    hQ.mono fun g hg => ⟨g, hg, fc_symm (pf_congr hk hL.ne g)⟩
  have h2 := ae_local hk g1 (m := 0) (fun _ _ => InnerProductSpace.harmonicAt_const 0) hin hL.ne h1
  have h3 : ∀ᵐ T ∂gffLaw W 0, q (restrictField L.win T) :=
    h2.mono fun T ⟨g, a, c⟩ => ⟨g, a, fc_trans (pf_congr hk hL.ne T) c⟩
  have hs1 : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have hs2 : StandardBorelSpace (Fld L.win) := LQGMetric.standardBorelSpace_distOn L.win
  have hprob : IsProbabilityMeasure (gffLaw W 0) := N25_2.isProbabilityMeasure_gffLaw g1.2
    (continuousOn_const.locallyIntegrableOn W.isOpen.measurableSet)
  have h4 := ae_map_of_ae (N25_2.measurable_restrictField hLW) h3
  have hid : HasLawOn b.law (id : Fld b.U → Fld b.U) b.law := ⟨aemeasurable_id, Measure.map_id⟩
  have h5 := (field_ac hp hb hid g1 hWU hL.ne hin.1 hin.2
    (l := L.sh) (discSheet_over hρ0 h0 L.N)).ae_le h4
  have hm : AEMeasurable (fun h : Fld b.U => L.sh.field L.win p (id h)) b.law :=
    ((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField hL.le)).aemeasurable
  exact (ae_of_ae_map hm h5).mono fun h hh _ => hh

end IGBlueprint.Lib.N29_12Fin
