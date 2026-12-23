import IGBlueprint.Lib.N40_3FinDefs
import IGBlueprint.Lib.N29_12FinPath
import IGBlueprint.Lib.N29_12FinTest

/-!
# Node 40.3: a path is a strand if helpers exist at once and never split

`strand_after`: let `u` be a path such that `exp ∘ u` follows ordinary rays at some times arbitrarily soon after the time `a`,
and which leaves no fresh ordinary ray that it has followed into a point. Then `u` is a strand at every time after `a`.
Deterministic. This splits `StrandPart` into the existence of helpers right after the switch (`RecruitPart`) and their
persistence (`PersistPart`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {φ : ℝ} {w : ℂ} {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}

/-- A labelled disc around a point with a given logarithm. -/
theorem lab_at (c : ℂ) : ∃ L : Lab, L.ok ⊤ ∧ Complex.exp c ∈ points L.win ∧ L.sh.log (Complex.exp c) = c := by
  have h0 : Complex.exp c ∈ points (⊤ : Window) := mem_univ _
  obtain ⟨d, l, -, h2, h3, h4, h5, -⟩ := exists_travel h0 (c := c) rfl
  have h6 : Complex.exp c ∈ points d.collar := by
    by_cases hd : 0 < d.r
    · exact inside_sub_collar d hd (subset_closure h2)
    · exfalso
      have : points d.inside = Metric.ball d.z d.r := points_ball _ _
      rw [this, Metric.ball_eq_empty.2 (not_lt.1 hd)] at h2
      exact h2
  obtain ⟨L, h7, h8, h9⟩ := exists_lab h3 h4 h6 (Complex.exp_ne_zero c)
  exact ⟨L, h7.mono le_top, h8, (h9 h8).symm.trans h5⟩

/-- Every labelled disc carries a good plane field. -/
def Charts (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (h : PlaneField) : Prop := ∀ L : Lab, L.ok ⊤ → ∃ g, Gd hk hG F φ w g ∧ Fits (U := ⊤) p.q p h L g

/-- **One step.** A helper just before `t₀` is a helper until some time after `t₀`. -/
theorem strand_step {h : PlaneField} (hc : Charts hk hG F φ w h) {u : ℝ → ℂ} {a : ℝ} (hu : ∀ t > a, ContinuousAt u t)
    (hs : ∀ t > a, Stick hk hG F φ w h u t) {t₀ : ℝ} (ha : a < t₀) :
    ∃ η > 0, ∀ t' ∈ Ioc (t₀ - η) t₀, a < t' → Fl (U := ⊤) hk hG F φ w p h u t' →
      ∀ r ∈ Ico t' (t₀ + η), Fl (U := ⊤) hk hG F φ w p h u r := by
  obtain ⟨L, hL, hx, hlog⟩ := lab_at (u t₀)
  obtain ⟨g, hg, hf⟩ := hc L hL
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 L.win.isOpen _ hx
  have hex : ContinuousAt (fun r => Complex.exp (u r)) t₀ := Complex.continuous_exp.continuousAt.comp (hu t₀ ha)
  have h1 : ∀ᶠ r in 𝓝 t₀, a < r ∧ (Complex.exp (u r) ∈ points L.win ∧ L.sh.log (Complex.exp (u r)) = u r) ∧
      Complex.exp (u r) ∈ Metric.ball (Complex.exp (u t₀)) (δ/2) :=
    (eventually_gt_nhds ha).and ((log_near (hu t₀ ha) rfl hL.over hx hlog).and (hex (Metric.ball_mem_nhds _ (half_pos hδ))))
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : ∀ r, t₀ - e < r → r < t₀ + e → a < r ∧
      (Complex.exp (u r) ∈ points L.win ∧ L.sh.log (Complex.exp (u r)) = u r) ∧
      Complex.exp (u r) ∈ Metric.ball (Complex.exp (u t₀)) (δ/2) := fun r r1 r2 =>
    h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  refine ⟨e/2, half_pos he, fun t' ht' hat H r hr => ?_⟩
  obtain ⟨-, ⟨b1, b2⟩, b3⟩ := h3 t' (by linarith [ht'.1]) (by linarith [ht'.2])
  obtain ⟨j, v, v', hv, -, hgm, hpast⟩ := H.chart hL hg hf b1 b2 (half_pos hδ)
  set y := ln F φ (rs j) g with hy
  have hR : Ridge y (rs j) := (hg.rd (j + 1)).ridge
  have hpast' : ∀ q ≤ v', y q ∈ points L.win := fun q hq => hball (by
    have := hpast q hq
    rw [Metric.mem_ball] at this b3 ⊢
    linarith [dist_triangle (y q) (Complex.exp (u t')) (Complex.exp (u t₀))])
  set B := t₀ + e/2 with hB
  have htB : t' < B := by have := ht'.2; simp only [hB]; linarith
  have hin : ∀ r ∈ Icc t' B, a < r ∧ (Complex.exp (u r) ∈ points L.win ∧ L.sh.log (Complex.exp (u r)) = u r) ∧
      Complex.exp (u r) ∈ Metric.ball (Complex.exp (u t₀)) (δ/2) := fun r hr =>
    h3 r (by linarith [hr.1, ht'.1]) (by have := hr.2; simp only [hB] at this; linarith)
  obtain ⟨σ, hσ, hfol⟩ := follow (x := fun r => Complex.exp (u r)) (y := y) (s := t') (t := v) (B := B)
    (fun r hr => (Complex.continuous_exp.continuousAt.comp (hu r (hin r hr).1)).continuousWithinAt) hR.cont
    (fun b _ => hR.arc b) (fun r _ hlim => by
      have h5 := hR.top.eventually (Bornology.isBounded_def.1 (Metric.isBounded_ball (x := Complex.exp (u r)) (r := 1)))
      obtain ⟨q, q1, q2⟩ := (h5.and (hlim (Metric.ball_mem_nhds _ one_pos))).exists
      exact q1 q2)
    (fun r hr b _ hrb hco => by
      -- the helper is replaced by a fresh one with a short past
      obtain ⟨r1, ⟨r2, r3⟩, -⟩ := hin r ⟨hr.1.le, hr.2.le⟩
      obtain ⟨δ', hδ', hb'⟩ := Metric.isOpen_iff.1 L.win.isOpen _ r2
      obtain ⟨i, s, s', hss, hfr, hgm', him⟩ := hg.cov (j + 1) b δ' hδ'
      have e1 : ln F φ (sk w (j + 1)) g = y := rfl
      rw [e1] at hgm' him
      have hp' : ∀ q ≤ s', ln F φ (rs i) g q ∈ points L.win := fun q hq =>
        hb' (by have := him ⟨q, hq, rfl⟩; rwa [← hrb] at this)
      exact (hs r r1 L g i s s' hL hg hf r2 r3 hss hp' hfr (hrb.trans hgm'.pos.symm)
        (hco.trans hgm'.co_neg)).trans hgm'.co.symm)
    hgm.co
  rcases hr.1.eq_or_lt with rfl | hlt
  · exact H
  have hrB : r ∈ Icc t' B := ⟨hr.1, hr.2.le⟩
  have hsB : σ r < σ B := hfol.mono hrB ⟨htB.le, le_rfl⟩ hr.2
  refine ⟨L, g, j, σ r, σ B, hL, hg, hf, (hin r hrB).2.1.1, (hin r hrB).2.1.2, hsB, fun q hq => ?_,
    germ_of_fol hfol ⟨hlt, hr.2⟩⟩
  rcases le_total q v with hqv | hqv
  · exact hpast' q (hqv.trans hv.le)
  · obtain ⟨q', hq', rfl⟩ := intermediate_value_Icc htB.le hfol.cont ⟨hσ ▸ hqv, hq⟩
    show y (σ q') ∈ _
    rw [hfol.pos q' hq']
    exact (hin q' hq').2.1.1

/-- **A path with helpers right after `a`, which are never left, is a strand after `a`.** -/
theorem strand_after {h : PlaneField} (hc : Charts hk hG F φ w h) {u : ℝ → ℂ} {a : ℝ}
    (hu : ∀ t > a, ContinuousAt u t) (hs : ∀ t > a, Stick hk hG F φ w h u t)
    (hr : ∀ ε > 0, ∃ t' ∈ Ioo a (a + ε), Fl (U := ⊤) hk hG F φ w p h u t') {t : ℝ} (ht : a < t) :
    Fl (U := ⊤) hk hG F φ w p h u t := by
  obtain ⟨t', ⟨h1, h2⟩, h3⟩ := hr (t - a) (by linarith)
  have h4 : t' < t := by linarith
  by_contra hcon
  let S := {r | t' ≤ r ∧ ¬ Fl (U := ⊤) hk hG F φ w p h u r}
  have hS : S.Nonempty := ⟨t, h4.le, hcon⟩
  have hbd : BddBelow S := ⟨t', fun r hr => hr.1⟩
  set T := sInf S
  have hT : t' ≤ T := le_csInf hS fun r hr => hr.1
  have hbelow : ∀ r, t' ≤ r → r < T → Fl (U := ⊤) hk hG F φ w p h u r := fun r r1 r2 => by
    by_contra hc
    exact absurd (csInf_le hbd ⟨r1, hc⟩) (not_le.2 r2)
  obtain ⟨η, hη, hstep⟩ := strand_step hc hu hs (h1.trans_le hT)
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s ∈ Ioc (T - η) T, t' ≤ s ∧ Fl (U := ⊤) hk hG F φ w p h u s := by
    rcases hT.eq_or_lt with he | hlt
    · exact ⟨T, ⟨by linarith, le_rfl⟩, hT, he ▸ h3⟩
    · obtain ⟨s, h5, h6⟩ := exists_between (max_lt hlt (show T - η < T by linarith))
      exact ⟨s, ⟨(le_max_right _ _).trans_lt h5, h6.le⟩, ((le_max_left _ _).trans_lt h5).le,
        hbelow s ((le_max_left _ _).trans_lt h5).le h6⟩
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := exists_lt_of_csInf_lt hS (show sInf S < T + η by linarith)
  refine hr2 ?_
  rcases lt_or_ge r s with h7 | h7
  · exact hbelow r hr1 (h7.trans_le hs1.2)
  · exact hstep s hs1 (h1.trans_le hs2) hs3 r ⟨h7, hr3⟩

end IGBlueprint.Lib.N40_3Fin
