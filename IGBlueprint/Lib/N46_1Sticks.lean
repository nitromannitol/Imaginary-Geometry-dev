import IGBlueprint.Lib.N46_1Forward
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N34_3_Center

/-! 46.1, piece `arm_sticks`: each time a regular ray is on a point of its facing wall it runs forward on that wall
for a short time. In the sector `period / 2 ≤ r` with `q ≤ 2` the wall is a simple conic line, the ray is a flow path
of the same angle, and two strands of one angle which touch merge forward (27.5 for the helpers, at `q ≤ 8/3`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
  {F : WPField (sd p.q).r → PlaneRay}

/-- A conic line of angle `φ` runs forward with every flow path of angle `φ` from each contact. -/
theorem ae_co_wall (h27 : N28_4Fin.Frozen27_5) (hp : p.good) (hk : flowing p.q) (hk' : p.q ≤ 8/3)
    (hG : PlaneGraph (sd p.q)) (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α))
    (hav : avoid p.q ≤ p.ρ) (φ : ℝ) (w : ℂ) :
    ∀ᵐ H ∂plaw p, Continuous (lf p S H φ 0) ∧
      ∀ (u : ℝ → ℂ) (t : ℝ), Fl hk hG F φ w p H u t → ∀ s, lf p S H φ 0 s = u t →
        Co (IGBlueprint.Lib.N29_12Fin.ex (lf p S H φ 0)) (IGBlueprint.Lib.N29_12Fin.ex u) s t := by
  filter_upwards [ae_hlp h27 hp hk hG hΦ hS φ φ 0, (hS φ).seq, ae_con hp hk.2 hΦ φ,
    ae_con_inj hp hk.2 hΦ hav φ] with H h1 ⟨i, hi⟩ hn hinj
  refine ⟨by rw [lf_eq hn hi]; exact (properLine hn _).cont, fun u t hu s hs => ?_⟩
  obtain ⟨L, g, -, -, -, hL, hg, hfit, hx, hlog, -, -, -⟩ := id hu
  obtain ⟨V, f, δ, hh⟩ := h1 L hL
  set x := Complex.exp (u t) with hxd
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 L.win.isOpen x hx
  obtain ⟨j, v, v', hv, hFr, hgm, hpast⟩ := hu.chart hL hg hfit hx hlog (half_pos hε)
  have hcl : closure (Metric.ball x (ε / 2)) ⊆ points L.win :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hεL)
  have hrd := hg.rd (j + 1)
  have hz : rs j ∈ points L.win := hcl (seed_mem (hrd.ridge) (t := v') hpast)
  have hN : fieldCongr (sd p.q).r (restrictField L.win f) (restrictField L.win g) := by
    rw [hh.field]; exact hfit
  have hpd := hh.pd j (hh.le hz)
  obtain ⟨T, T', hvT, hTa, e, he⟩ := start_plane hpd hrd hh.le hN hz (v := v) fun q hq =>
    hεL (Metric.ball_subset_ball (by linarith) (hpast q (hq.trans hv.le)))
  set c := Passage.fromRay V (rs j) (δ j) (.flow p.q 0 0) φ 0 with hc
  set M := Passage.fromRay ⊤ 0 (S φ H) p φ 0 with hM
  have hMp : M.pos = pos (con Φ φ H) 0 := by
    rw [hM, hi]; exact funext hn.pos_eq
  have hex : IGBlueprint.Lib.N29_12Fin.ex (lf p S H φ 0) = pos (con Φ φ H) 0 := by
    rw [lf_eq hn hi, ← prj_zero, prj_line hn]
  have hcI : ∀ q ≤ T', q ∈ c.I := fun q hq => low_alive hTa hq
  have he2 : ∀ r : Iic T, c.pos (e r) = ln F φ (rs j) g r := fun r => by
    rw [← he r]; exact hpd.fine.pos_eq (hcI _ (e r).2)
  set t' : ℝ := ((e ⟨v, hvT.le⟩ : Iic T') : ℝ) with ht'
  have htI : t' ∈ c.I := hcI _ (e ⟨v, hvT.le⟩).2
  have hg2 : Germ (ln F φ (rs j) g) c.pos v t' := germ_of_iso e he2 ⟨v, hvT.le⟩ hvT
  have hfc : c.fresh t' := fresh_of_fr hpd.fine.isPath htI (Fr.iso e he2 ⟨v, hvT.le⟩ hFr)
  have hsM : s ∈ M.I := by
    have : s ∈ N25_6Fin.Alive (around ⊤ 0) (S φ H) := by rw [hi, hn.alive]; trivial
    exact this
  have hfM : M.fresh s := by
    rw [hM, hi]
    refine hn.fresh_iff.2 (fr_of_ridge (hn.ridge 0) (hn.ne_seed s) fun r hr h => hr.ne (hinj ?_))
    simpa [pos] using h
  have hMx : M.pos s = x := by
    rw [hMp, ← hex, hxd, ← hs]; rfl
  have hcx : c.pos t' = x := by rw [hg2.pos, hgm.pos]
  have hmk : L.sh.marked ⊤ (S φ H) s 0 := by
    show L.sh.log (Ray.atPoint ⊤ 0 (S φ H) s) = deck 0 (Ray.logPath (around ⊤ 0) (S φ H) s)
    have h2 : Ray.atPoint ⊤ 0 (S φ H) s = x := by
      rw [hi, N29_1.atPoint_sequence (logProps hn).toTipProps, ← hMx, hMp]
      exact (add_zero _).symm
    rw [h2, hlog, ← hs, N29_1.around_top_zero]; rfl
  obtain ⟨O, X, hrule⟩ := hh.rule j (hh.le hz) s t' ⟨hfM, hfc, hMx.trans hcx.symm⟩
    (by rw [hMx]; exact hx) hmk
  have hoff : M.offset = c.offset := by
    change -φ * p.σ - (0 : ℤ) * p.r = -φ * p.σ - (0 : ℤ) * (sd p.q).r
    push_cast; ring
  have hMP : IsPath M := by rw [hM, hi]; exact hn.isPath
  have key : Co M.pos c.pos s t' := co_of_rule hk hk' hMP hpd.fine.isPath hsM htI hoff hrule
  rw [hMp, ← hex] at key
  exact key.trans (hgm.trans hg2).co.symm

/-- Forward agreement of the exponentials is forward agreement of the continuous logarithms. -/
theorem stick_of_co {w u : ℝ → ℂ} (hw : Continuous w) (hu : Continuous u) {s t : ℝ} (he : w s = u t)
    (h : Co (IGBlueprint.Lib.N29_12Fin.ex w) (IGBlueprint.Lib.N29_12Fin.ex u) s t) :
    ∃ r > t, ∀ τ ∈ Icc t r, ∃ s' ≥ s, u τ = w s' := by
  obtain ⟨s1, hs1, σ, h0, hc, hm, hp⟩ := h
  set d : ℝ → ℂ := fun q => u (σ q) - w q with hd
  have hdc : ContinuousOn d (Icc s s1) :=
    (hu.comp_continuousOn hc).sub hw.continuousOn
  have hint : ∀ q ∈ Icc s s1, ∃ n : ℤ, d q = n * (2 * π * Complex.I) := by
    intro q hq
    have h1 : Complex.exp (u (σ q)) = Complex.exp (w q) := hp q hq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, by simp only [hd]; rw [hn]; ring⟩
  have hd0 : d s = 0 := by simp only [hd, h0, he, sub_self]
  have him : ∀ q (n : ℤ), d q = n * (2 * π * Complex.I) → (d q).im = n * (2 * π) := by
    intro q n hn
    rw [hn]; simp
  have hzero : ∀ q ∈ Icc s s1, d q = 0 := by
    intro q hq
    obtain ⟨n, hn⟩ := hint q hq
    by_cases hn0 : n = 0
    · rw [hn, hn0]; simp
    exfalso
    have hic : ContinuousOn (fun q => |(d q).im|) (Icc s q) :=
      (Complex.continuous_im.comp_continuousOn (hdc.mono (Icc_subset_Icc le_rfl hq.2))).abs
    have h1 : π ∈ Icc (|(d s).im|) (|(d q).im|) := by
      rw [hd0, him q n hn]
      refine ⟨by simpa using Real.pi_pos.le, ?_⟩
      have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
      nlinarith [Real.pi_pos]
    obtain ⟨q', hq', e⟩ := intermediate_value_Icc hq.1 hic h1
    obtain ⟨m, hm'⟩ := hint q' ⟨hq'.1, hq'.2.trans hq.2⟩
    have e' : |(m : ℝ) * (2 * π)| = π := by rw [← him q' m hm']; exact e
    rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)] at e'
    have h3 : |(m : ℝ)| * 2 = 1 := by
      have := Real.pi_pos
      exact mul_right_cancel₀ this.ne' (by rw [one_mul]; linear_combination e')
    have h4 : |m| * 2 = 1 := by exact_mod_cast h3
    omega
  refine ⟨σ s1, h0 ▸ hm (left_mem_Icc.2 hs1.le) (right_mem_Icc.2 hs1.le) hs1, fun τ hτ => ?_⟩
  obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc hs1.le hc (by rw [h0]; exact hτ)
  exact ⟨q, hq.1, sub_eq_zero.1 (hzero q hq)⟩

/-- A sample of the conic ray which takes every aligned lift of the version. -/
theorem exists_smp_aligned (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) (α : ℝ) :
    ∃ S, Smp p Φ α S ∧ ∀ᵐ h ∂plaw p, ∀ j : ℤ,
      ((con Φ α h).addIndex j).aligned p (moveField ⊤ 0 (α * p.σ) h) →
        S h = ((con Φ α h).addIndex j).sequence := by
  obtain ⟨S, h1, h2, h3⟩ := exists_sample hp hΦ 0 α
  refine ⟨S, ⟨h1, h2, ?_⟩, h3⟩
  have hc := ae_read hp hΦ 0 (α * p.σ)
    (Q := fun y => ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep) (ae_entrance_aligned hp)
  have hr := r_pos hp
  filter_upwards [h3, hc, ae_con hp hk hΦ α] with h h4 ⟨i, h5⟩ hn
  set H := moveField (⊤ : Window) 0 (α * p.σ) h with hH
  set m := ⌊H (unitTest ⊤) / p.r⌋
  have hrep : shift (nf p.r 0 (α * p.σ) h).rep ((m : ℝ) * p.r) = H := by
    change shift (reduceField p.r H).rep ((m : ℝ) * p.r) = H
    rw [N21_2.rep_reduce hr, N21_2.canon, N25_2Pin.shift_shift]
    have hm : ((-m : ℤ) : ℝ) * p.r + (m : ℝ) * p.r = 0 := by push_cast; ring
    rw [hm, N25_2Pin.shift_zero]
  have hal := N29_1.aligned_add_int
    (N24_5Ray.atTip_of_generated (fun T => (hn.full.can.2 T).1) 0).1 h5 m
  change ((con Φ α h).addIndex (i + m)).aligned _
    (shift (nf p.r 0 (α * p.σ) h).rep ((m : ℝ) * p.r)) at hal
  rw [hrep] at hal
  exact ⟨i + m, h4 _ hal⟩

/-- One regular ray of height `α χ` sticks to the wall of angle `α`. -/
theorem ae_sticks_arm (hp : p.good) (hk : p.q < 4) (hk' : p.q ≤ 8/3) (hav : avoid p.q ≤ p.ρ) (u : ℂ)
    (α v : ℝ) (hv : α * (sd p.q).σ = v) :
    ∀ᵐ x ∂wpField p.r,
      Sticks (regularStart p x.rep u v) (sheets p α (originRay p α x.rep).sequence 0) := by
  have h28 : Frozen28_2 := @N28_2Proof.n28_2
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  have h273 : Frozen27_3 := frozen27_3
  have hf := flowing_of hp hk
  have hr := N21_2.seed_r_pos hp
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hf
  have hΦ := N40_2Rep.planeVersion_spec hp hk
  choose S hS hal using fun β => exists_smp_aligned hp hk hΦ β
  have hb := fits_conic hp
  have h1 := part_one h273 h27 h28 hp hk hb (u := u) v trivial
  have hfl : ∀ᵐ h ∂plaw p, Continuous (offGraph (.plane p.r) p u v h).u ∧
      ∀ t > 0, Fl hf hG F α (Complex.exp u) p h (offGraph (.plane p.r) p u v h).u t := by
    filter_upwards [h1.2, ae_gh h273 h27 h28 hp hf hb hG hF α (Complex.exp u)] with h h2 h3
    exact ⟨h2.1.1.1, fun t ht => fl_of_cont hv h3 h2.1 ht⟩
  have hmain : ∀ᵐ h ∂plaw p, Sticks (offGraph (.plane p.r) p u v h) (sheets p α (S α h) 0) := by
    filter_upwards [hfl, ae_co_wall h27 hp hf hk' hG hΦ hS hav α (Complex.exp u)] with h h2 h3 t ht s hs
    have e : (sheets p α (S α h) 0).pos = lf p S h α 0 := rfl
    rw [e] at hs ⊢
    exact stick_of_co h3.1 h2.1 hs.symm (h3.2 _ t (h2.2 t ht) s hs.symm)
  have hlaw : plaw p = (wpField p.r).map ModField.rep := N28_3.plane_background_law hp
  have hm := (N21_2.measurable_rep hr).aemeasurable (μ := wpField p.r)
  have hmain' := ae_of_ae_map hm (hlaw ▸ hmain)
  have hal' := ae_of_ae_map hm (hlaw ▸ hal α)
  filter_upwards [hmain', hal', (N40_2Rep.originRay_spec hp hk α).2] with x h2 h3 h4
  have hmv : moveField ⊤ 0 (α * p.σ) x.rep = shift x.rep (α * p.σ) :=
    N34_3.moveField_zero_eq_shift _ _
  set j := Classical.epsilon fun j =>
    ((planeVersion p (reduceField p.r (shift x.rep (α * p.σ)))).addIndex j).aligned p
      (shift x.rep (α * p.σ)) with hj
  have ho : originRay p α x.rep
      = (planeVersion p (reduceField p.r (shift x.rep (α * p.σ)))).addIndex j := rfl
  have hcon : con (planeVersion p) α x.rep
      = planeVersion p (reduceField p.r (shift x.rep (α * p.σ))) := by
    unfold con nf
    rw [hmv]
  have h5 := h3 j (by rw [hcon, hmv, ← ho]; exact h4)
  rw [hcon, ← ho] at h5
  rw [regularStart_rep hr x u v, ← h5]
  exact h2

/-- **The piece `arm_sticks` of 46.1.** -/
theorem arm_sticks (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      Sticks (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      Sticks (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 := by
  have hk := N40_2Rep.sector_q_lt hp
  obtain ⟨-, hq, hg, hper⟩ := hp
  have hq0 : 0 < p.q := hg.1
  have hq2 : p.q ≤ 2 := by
    rw [hq]; unfold dual; rw [div_le_iff₀ (by linarith)]; linarith
  have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq0
  have hss : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hq0.le
  have hχ : chi p.q = (2 - p.q / 2) / Real.sqrt p.q := by
    show 2 / Real.sqrt p.q - Real.sqrt p.q / 2 = _
    field_simp
    nlinarith [hss]
  have hav : avoid p.q ≤ p.ρ := by
    have h1 : π * chi p.q ≤ (p.ρ + 2) * (π / Real.sqrt p.q) := by
      have e : period p.q / 2 = π * chi p.q := by unfold period; ring
      rw [← e]; exact hper
    have h2 : (2 - p.q / 2) * (π / Real.sqrt p.q) ≤ (p.ρ + 2) * (π / Real.sqrt p.q) := by
      refine le_trans (le_of_eq ?_) h1
      rw [hχ]; ring
    have h3 := le_of_mul_le_mul_right h2 (div_pos Real.pi_pos hsq)
    unfold avoid; linarith
  have hσ : (sd p.q).σ = chi p.q := rfl
  have ha := ae_sticks_arm (p := p) hg hk (by linarith) hav u (π / 2) (period p.q / 4)
    (by rw [hσ]; unfold period; ring)
  have hb := ae_sticks_arm (p := p) hg hk (by linarith) hav u (3 * π / 2) (3 * period p.q / 4)
    (by rw [hσ]; unfold period; ring)
  filter_upwards [ha, hb] with x h1 h2 _
  exact ⟨h1, h2⟩

end IGBlueprint.Lib.N46_1
