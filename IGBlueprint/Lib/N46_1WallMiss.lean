import IGBlueprint.Lib.N46_1Sticks

/-!
# 46.1: an arm never meets the wall of the other side

At a contact of a regular ray with a ray from the origin whose angle differs from its own by `π`, the difference of
heights is an odd multiple of `π χ`. The rule of 27.5 allows none of these when `κ ≤ 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
  {F : WPField (sd p.q).r → PlaneRay}

/-- A conic line at angle `φ ± π` is not met by the flow paths of angle `φ`. -/
theorem ae_off_line (h27 : N28_4Fin.Frozen27_5) (hp : p.good) (hk : flowing p.q) (hq2 : p.q ≤ 2)
    (hG : PlaneGraph (sd p.q)) (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α))
    (hav : avoid p.q ≤ p.ρ) (φ β : ℝ) (hφβ : β - φ = π ∨ β - φ = -π) (w : ℂ) :
    ∀ᵐ H ∂plaw p, ∀ (u : ℝ → ℂ) (t : ℝ), Fl hk hG F φ w p H u t → ∀ s, lf p S H β 0 s ≠ u t := by
  filter_upwards [ae_hlp h27 hp hk hG hΦ hS φ β 0, (hS β).seq, ae_con hp hk.2 hΦ β,
    ae_con_inj hp hk.2 hΦ hav β] with H h1 ⟨i, hi⟩ hn hinj
  intro u t hu s hs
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
  set M := Passage.fromRay ⊤ 0 (S β H) p β 0 with hM
  have hMp : M.pos = pos (con Φ β H) 0 := by
    rw [hM, hi]; exact funext hn.pos_eq
  have hex : IGBlueprint.Lib.N29_12Fin.ex (lf p S H β 0) = pos (con Φ β H) 0 := by
    rw [lf_eq hn hi, ← prj_zero, prj_line hn]
  have hcI : ∀ q ≤ T', q ∈ c.I := fun q hq => low_alive hTa hq
  have he2 : ∀ r : Iic T, c.pos (e r) = ln F φ (rs j) g r := fun r => by
    rw [← he r]; exact hpd.fine.pos_eq (hcI _ (e r).2)
  set t' : ℝ := ((e ⟨v, hvT.le⟩ : Iic T') : ℝ) with ht'
  have htI : t' ∈ c.I := hcI _ (e ⟨v, hvT.le⟩).2
  have hg2 : Germ (ln F φ (rs j) g) c.pos v t' := germ_of_iso e he2 ⟨v, hvT.le⟩ hvT
  have hfc : c.fresh t' := fresh_of_fr hpd.fine.isPath htI (Fr.iso e he2 ⟨v, hvT.le⟩ hFr)
  have hsM : s ∈ M.I := by
    have : s ∈ N25_6Fin.Alive (around ⊤ 0) (S β H) := by rw [hi, hn.alive]; trivial
    exact this
  have hfM : M.fresh s := by
    rw [hM, hi]
    refine hn.fresh_iff.2 (fr_of_ridge (hn.ridge 0) (hn.ne_seed s) fun r hr h => hr.ne (hinj ?_))
    simpa [pos] using h
  have hMx : M.pos s = x := by
    rw [hMp, ← hex, hxd, ← hs]; rfl
  have hcx : c.pos t' = x := by rw [hg2.pos, hgm.pos]
  have hmk : L.sh.marked ⊤ (S β H) s 0 := by
    show L.sh.log (Ray.atPoint ⊤ 0 (S β H) s) = deck 0 (Ray.logPath (around ⊤ 0) (S β H) s)
    have h2 : Ray.atPoint ⊤ 0 (S β H) s = x := by
      rw [hi, N29_1.atPoint_sequence (logProps hn).toTipProps, ← hMx, hMp]
      exact (add_zero _).symm
    rw [h2, hlog, ← hs, N29_1.around_top_zero]; rfl
  obtain ⟨O, X, hrule⟩ := hh.rule j (hh.le hz) s t' ⟨hfM, hfc, hMx.trans hcx.symm⟩
    (by rw [hMx]; exact hx) hmk
  have hMP : IsPath M := by rw [hM, hi]; exact hn.isPath
  have hχ : 0 < chi p.q := by
    have h0 : 0 < p.q := hp.1
    have h1 : 0 < Real.sqrt p.q := Real.sqrt_pos.2 h0
    have h2 : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt h0.le
    have e : chi p.q = (2 - p.q / 2) / Real.sqrt p.q := by
      show 2 / Real.sqrt p.q - Real.sqrt p.q / 2 = _
      field_simp
      nlinarith [h2]
    rw [e]
    exact div_pos (by linarith) h1
  have hlam : 2 * lam p.q - π * chi p.q ≤ π * chi p.q := by
    have h0 : 0 < p.q := hp.1
    have h1 : 0 < Real.sqrt p.q := Real.sqrt_pos.2 h0
    have h2 : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt h0.le
    have e : chi p.q = (2 - p.q / 2) / Real.sqrt p.q := by
      show 2 / Real.sqrt p.q - Real.sqrt p.q / 2 = _
      field_simp
      nlinarith [h2]
    have h3 : lam p.q ≤ π * chi p.q := by
      rw [e, show lam p.q = π * (1 / Real.sqrt p.q) by unfold lam InteractingSLE.sleLambda; ring]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      exact div_le_div_of_nonneg_right (by linarith) h1.le
    linarith
  -- the heights at a contact differ by an odd multiple of `π χ`
  have hodd : ∀ d, M.raises c p.q d → π * chi p.q ≤ |d| := by
    rintro d ⟨j, hj⟩
    have hoff : c.offset - M.offset = (β - φ) * chi p.q := by
      change (-φ * p.σ - (0 : ℤ) * (sd p.q).r) - (-β * p.σ - (0 : ℤ) * p.r) = (β - φ) * p.σ
      push_cast; ring
    obtain ⟨n, hn1⟩ : ∃ n : ℤ, d = (2 * n + 1) * (π * chi p.q) := by
      rcases hφβ with h | h
      · exact ⟨j, by rw [hj, hoff, h]; unfold period; ring⟩
      · exact ⟨j - 1, by rw [hj, hoff, h]; unfold period; push_cast; ring⟩
    have h1 : (1 : ℝ) ≤ |(2 * n + 1 : ℝ)| := by
      have : (1 : ℤ) ≤ |2 * n + 1| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h2 : 0 < π * chi p.q := mul_pos Real.pi_pos hχ
    rw [hn1, abs_mul, abs_of_pos h2]
    exact le_mul_of_one_le_left h2.le h1
  by_cases hin : M.sameIn c s t'
  · have hout := (hrule.1 hin).2
    have h0 := raises_of_out (hMP.arc s hsM) (hpd.fine.isPath.arc t' htI)
      ((matchedOut_iff hMP hpd.fine.isPath hsM htI).1 hout)
    have := hodd 0 h0
    rw [abs_zero] at this
    exact absurd this (not_le.2 (mul_pos Real.pi_pos hχ))
  · obtain ⟨-, ⟨e, d, hd⟩, h2, -⟩ := hrule.2.1 hin
    obtain ⟨⟨h3, h4⟩, h5, -⟩ := h2 e d hd
    have h6 := hodd d h5
    have h7 : |e.sign * d| < π * chi p.q := abs_lt.2 ⟨by linarith, h4.trans_le hlam⟩
    have h8 : |e.sign * d| = |d| := by
      cases e <;> simp [Side.sign]
    linarith

/-- A regular ray of angle `α` does not meet the lift `0` of the ray from the origin of angle `α ± π`. -/
theorem ae_off_arm (hp : p.good) (hk : p.q < 4) (hq2 : p.q ≤ 2) (hav : avoid p.q ≤ p.ρ) (u : ℂ)
    (α β v : ℝ) (hv : α * (sd p.q).σ = v) (hαβ : β - α = π ∨ β - α = -π) :
    ∀ᵐ x ∂wpField p.r, ∀ t > 0, ∀ s,
      (sheets p β (originRay p β x.rep).sequence 0).pos s ≠ (regularStart p x.rep u v).u t := by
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
  have hmain : ∀ᵐ h ∂plaw p, ∀ t > 0, ∀ s,
      (sheets p β (S β h) 0).pos s ≠ (offGraph (.plane p.r) p u v h).u t := by
    filter_upwards [hfl, ae_off_line h27 hp hf hq2 hG hΦ hS hav α β hαβ (Complex.exp u)]
      with h h2 h3 t ht s
    exact h3 _ t (h2.2 t ht) s
  have hlaw : plaw p = (wpField p.r).map ModField.rep := N28_3.plane_background_law hp
  have hm := (N21_2.measurable_rep hr).aemeasurable (μ := wpField p.r)
  have hmain' := ae_of_ae_map hm (hlaw ▸ hmain)
  have hal' := ae_of_ae_map hm (hlaw ▸ hal β)
  filter_upwards [hmain', hal', (N40_2Rep.originRay_spec hp hk β).2] with x h2 h3 h4
  have hmv : moveField ⊤ 0 (β * p.σ) x.rep = shift x.rep (β * p.σ) :=
    N34_3.moveField_zero_eq_shift _ _
  set j := Classical.epsilon fun j =>
    ((planeVersion p (reduceField p.r (shift x.rep (β * p.σ)))).addIndex j).aligned p
      (shift x.rep (β * p.σ)) with hj
  have ho : originRay p β x.rep
      = (planeVersion p (reduceField p.r (shift x.rep (β * p.σ)))).addIndex j := rfl
  have hcon : con (planeVersion p) β x.rep
      = planeVersion p (reduceField p.r (shift x.rep (β * p.σ))) := by
    unfold con nf
    rw [hmv]
  have h5 := h3 j (by rw [hcon, hmv, ← ho]; exact h4)
  rw [hcon, ← ho] at h5
  rw [regularStart_rep hr x u v, ← h5]
  exact h2

end IGBlueprint.Lib.N46_1
