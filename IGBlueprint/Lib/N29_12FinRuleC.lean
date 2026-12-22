import IGBlueprint.Lib.N29_12FinRuleB

/-!
# Node 29.12: the contact rule for all conic lines

For `avoid q ≤ ρ` a conic ray is simple, hence fresh at all times, and the strand can be chosen
fresh. So 27.5 for the helpers of a disc gives the rule (`rule_above`). `ae_rule`: both cases.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
  {F : WPField (sd p.q).r → PlaneRay}

theorem ae_con_inj (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) (hav : avoid p.q ≤ p.ρ)
    (α : ℝ) : ∀ᵐ h ∂plaw p, Function.Injective (con Φ α h).η := by
  refine ae_read hp hΦ 0 _ (Q := fun y => Function.Injective y.1.η) ?_
  have h1 := N23_1.ae_simple_lift_of_avoid hp hk hav
  rw [← N24_5.Closed.map_fst_entrance hp] at h1
  exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun y hy => hy.2.1

/-- A fresh visit of a passage from the freshness of its positions. -/
theorem fresh_of_fr {a : Passage} (ha : IsPath a) {s : ℝ} (hs : s ∈ a.I) (h : Fr a.pos s) :
    a.fresh s :=
  ⟨ha.arc s hs, ⟨hs, self_mem_Iic⟩, fun N hN hcl => h N hN (by
    refine closure_mono (image_mono ?_) hcl
    rintro q ⟨⟨-, h1⟩, h2⟩
    exact ⟨h1, h2⟩)⟩

theorem rule_above (h27 : N28_4Fin.Frozen27_5)
    (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) (hav : avoid p.q ≤ p.ρ) (φ : ℝ) (w : ℂ)
    (α : ℝ) (m : ℤ) : ∀ᵐ H ∂plaw p, Rule hk hG F φ w S H α m := by
  filter_upwards [ae_hlp h27 hp hk hG hΦ hS φ α m, (hS α).seq, ae_con hp hk.2 hΦ α,
    ae_con_inj hp hk.2 hΦ hav α] with H h1 ⟨i, hi⟩ hn hinj u t hu s hs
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
  set M := Passage.fromRay ⊤ 0 (S α H) p α m with hM
  have hMp : M.pos = pos (con Φ α H) 0 := by
    rw [hM, hi]; exact funext hn.pos_eq
  have hex : ex (lf p S H α m) = pos (con Φ α H) 0 := by rw [lf_eq hn hi, ← prj_zero, prj_line hn]
  have hcI : ∀ q ≤ T', q ∈ c.I := fun q hq => low_alive hTa hq
  have he2 : ∀ r : Iic T, c.pos (e r) = ln F φ (rs j) g r := fun r => by
    rw [← he r]; exact hpd.fine.pos_eq (hcI _ (e r).2)
  set t' : ℝ := ((e ⟨v, hvT.le⟩ : Iic T') : ℝ) with ht'
  have htI : t' ∈ c.I := hcI _ (e ⟨v, hvT.le⟩).2
  have hg2 : Germ (ln F φ (rs j) g) c.pos v t' := germ_of_iso e he2 ⟨v, hvT.le⟩ hvT
  have hfc : c.fresh t' := fresh_of_fr hpd.fine.isPath htI (Fr.iso e he2 ⟨v, hvT.le⟩ hFr)
  have hsM : s ∈ M.I := by
    have : s ∈ N25_6Fin.Alive (around ⊤ 0) (S α H) := by rw [hi, hn.alive]; trivial
    exact this
  have hfM : M.fresh s := by
    rw [hM, hi]
    refine hn.fresh_iff.2 (fr_of_ridge (hn.ridge 0) (hn.ne_seed s) fun r hr h => hr.ne (hinj ?_))
    simpa [pos] using h
  have hMx : M.pos s = x := by
    rw [hMp, ← hex, hxd, ← hs]; rfl
  have hcx : c.pos t' = x := by rw [hg2.pos, hgm.pos]
  have hmk : L.sh.marked ⊤ (S α H) s m := by
    show L.sh.log (Ray.atPoint ⊤ 0 (S α H) s) = deck m (Ray.logPath (around ⊤ 0) (S α H) s)
    have h2 : Ray.atPoint ⊤ 0 (S α H) s = x := by
      rw [hi, N29_1.atPoint_sequence (logProps hn).toTipProps, ← hMx, hMp]
      exact (add_zero _).symm
    rw [h2, hlog, ← hs, N29_1.around_top_zero]; rfl
  obtain ⟨O, X, hrule⟩ := hh.rule j (hh.le hz) s t' ⟨hfM, hfc, hMx.trans hcx.symm⟩
    (by rw [hMx]; exact hx) hmk
  have hoff : c.offset - M.offset = α * p.σ + m * p.r - φ * p.σ := by
    change (-φ * p.σ - (0 : ℤ) * (sd p.q).r) - (-α * p.σ - m * p.r) = _
    push_cast; ring
  have hMP : IsPath M := by rw [hM, hi]; exact hn.isPath
  have key : Con p.q (α * p.σ + m * p.r - φ * p.σ) M.pos c.pos s t' := by
    rw [← hoff]
    refine ⟨fun ⟨n, hD⟩ => cr_of_rule hMP hpd.fine.isPath hsM htI
      ⟨-n, by rw [hD]; push_cast; ring⟩ hrule, fun hD => nr_of_rule hMP hpd.fine.isPath hsM htI
        (fun ⟨n, h2⟩ => hD ⟨-n, by push_cast; linarith⟩) (hMx.trans hcx.symm) hrule⟩
  rw [hMp, ← hex] at key
  exact Con.germ (Germ.refl _ _) (hgm.trans hg2) key

/-- **The contact rule between conic lines and flow paths.** -/
theorem ae_rule (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2)
    (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F)
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) (φ : ℝ) (w : ℂ)
    (α : ℝ) (m : ℤ) : ∀ᵐ H ∂plaw p, Rule hk hG F φ w S H α m := by
  rcases lt_or_ge p.ρ (avoid p.q) with hav | hav
  · exact rule_below h273 h27 h28 hp hk hG hF hΦ hS hav φ w α m
  · exact rule_above h27 hp hk hG hΦ hS hav φ w α m

end IGBlueprint.Lib.N29_12Fin
