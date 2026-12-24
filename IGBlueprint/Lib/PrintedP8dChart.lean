import IGBlueprint.Lib.N29_12FinRuleC

/-!
# Theorem 1.7 for two lines: the ordinary ray at a contact

At a positive time of a line from off the singularity, seen in a rational disc, every family of
ordinary rays for the field of a larger disc has a ray which, near a fresh time of its own, reads
the same arc as the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedP8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

/-- The ray of one member of a family of a disc, as a passage. -/
abbrev helper (p : Seed) (V : Window) (δ : ℕ → Ray) (n : ℕ) (φ : ℝ) : Passage :=
  Passage.fromRay V (rs n) (δ n) (.flow p.q 0 0) φ 0

theorem chart_at {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
    {F : WPField (sd p.q).r → PlaneRay} {U : Window} {h : Fld U} {φ : ℝ} {w : ℂ} {u : ℝ → ℂ}
    {t : ℝ} (hu : Fl hk hG F φ w p h u t) {L : Lab} (hL : L.ok U) {g : PlaneField}
    (hg : Gd hk hG F φ w g) (hfit : Fits p.q p h L g)
    (hx : Complex.exp (u t) ∈ points L.win) (hlog : L.sh.log (Complex.exp (u t)) = u t)
    {V : Window} {f : Fld V} {δ : ℕ → Ray} (hLV : L.win ≤ V)
    (hfield : restrictField L.win f = L.sh.field L.win p h)
    (hpd0 : ∀ n, rs n ∈ points L.win → Pd hk hG φ (rs n) f (δ n)) :
    ∃ (n : ℕ) (t' : ℝ), rs n ∈ points L.win ∧ t' ∈ (helper p V δ n φ).I ∧
      (helper p V δ n φ).fresh t' ∧
      Germ (fun r => Complex.exp (u r)) (helper p V δ n φ).pos t t' := by
  set x := Complex.exp (u t) with hxd
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 L.win.isOpen x hx
  obtain ⟨j, v, v', hv, hFr, hgm, hpast⟩ := hu.chart hL hg hfit hx hlog (half_pos hε)
  have hcl : closure (Metric.ball x (ε / 2)) ⊆ points L.win :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hεL)
  have hrd := hg.rd (j + 1)
  have hz : rs j ∈ points L.win := hcl (seed_mem (hrd.ridge) (t := v') hpast)
  have hN : fieldCongr (sd p.q).r (restrictField L.win f) (restrictField L.win g) := by
    rw [hfield]; exact hfit
  have hpd := hpd0 j hz
  obtain ⟨T, T', hvT, hTa, e, he⟩ := start_plane hpd hrd hLV hN hz (v := v) fun q hq =>
    hεL (Metric.ball_subset_ball (by linarith) (hpast q (hq.trans hv.le)))
  set c := helper p V δ j φ with hc
  have hcI : ∀ q ≤ T', q ∈ c.I := fun q hq => low_alive hTa hq
  have he2 : ∀ r : Iic T, c.pos (e r) = ln F φ (rs j) g r := fun r => by
    rw [← he r]; exact hpd.fine.pos_eq (hcI _ (e r).2)
  set t' : ℝ := ((e ⟨v, hvT.le⟩ : Iic T') : ℝ) with ht'
  have htI : t' ∈ c.I := hcI _ (e ⟨v, hvT.le⟩).2
  have hg2 : Germ (ln F φ (rs j) g) c.pos v t' := germ_of_iso e he2 ⟨v, hvT.le⟩ hvT
  have hfc : c.fresh t' := fresh_of_fr hpd.fine.isPath htI (Fr.iso e he2 ⟨v, hvT.le⟩ hFr)
  exact ⟨j, t', hz, htI, hfc, hgm.trans hg2⟩

end IGBlueprint.PrintedP8d
