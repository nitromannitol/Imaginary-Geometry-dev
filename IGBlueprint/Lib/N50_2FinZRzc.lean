import IGBlueprint.Lib.N50_2FinZPst
import IGBlueprint.Lib.N50_2FinZTld

/-!
# Node 50.2, step `LastStep`: the realization at the place of the target

`rzc_det`: a host `d` with marks and a label `w` in its upper disk, with an inverted ray `x` seen from `w`. Up to the time of the label `z` the clock
and the path of `d` are those of `x`; after this time they are those of the radial path to the target of `d`. Together: `Rzc d α Γ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N34_5Fin (sheet_pos)
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N36_2Fin (rm rm_eq rm_anti rm_self rm_sub)

variable {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} {w : ℂ} {i : Inward} {x : PlaneRay}

/-- The chart of the start of the radial path. -/
theorem Mh_start (hc : d.clean) (S : Site d) (Rr : Rgd d.q (RT d.K d.q d.g)) :
    d.inC (pt 0) = pt (Mh d (Complex.exp (Complex.I * lc (RT d.K d.q d.g) 0)) + d.u) := by
  rw [← tip_Mh hc S Rr 0, ← lc_exp Rr.gen d.q Rr.start 0, lc_zero Rr.gen, mul_zero, Complex.exp_zero, mul_one, N49_2Fin.dth_start S.q_mem]

/-- **The realization from the marks**, with a clock and a path. -/
theorem rcu_of (M : Mk d q L R a b) (hw : Wo d.k (d.b.walls d.j)) {α : ℝ → ℝ} {Γ : ℝ → ℂ} (h1 : Lvl (trc d.c d.u) α)
    (h2 : ∀ t, Inc (trc d.c d.u) α t → (trc d.c d.u).η t = Complex.exp (Γ (α t))) (h3 : Continuous Γ)
    (h4 : Tendsto (Complex.re ∘ Γ) atBot atTop) (h5 : Tendsto (Complex.re ∘ Γ) atTop atBot) (h2K : 2 < d.k) :
    ∃ E E' D, Rcu d.k E E' D d.c d.u (wA d) (wP d) α Γ := by
  have DV : d.c.onDisks d.k (d.b.walls d.j) d.u .left := M.left h2K
  obtain ⟨E, E', W, F, hE, hE'⟩ := M.geo.world
  have hu : d.u ∈ range q := M.u ▸ mem_range_self b
  obtain ⟨n, hn⟩ := hE b
  obtain ⟨m, hm'⟩ := hE' b
  have nE := W.nL _ hu
  have nE' := W.nR _ hu
  have hwl : d.b.walls d.j = ((E d.u).sequence, ((E' d.u).addIndex (m - n)).sequence) := by
    rw [← M.wu, hn, hm', M.u, N34_5Fin.wls_eq nE]
  have eA : (wA d).pos = line (E d.u) 0 := by
    have := sheet_pos nE (Seed.flow d.k 0 0) (π / 2) 0 0
    rw [N26_1Fin.addIndex_zero, add_zero] at this
    unfold wA; rw [hwl]; exact this
  have eP : (wP d).pos = line (E' d.u) (m - n + 1) := by unfold wP; rw [hwl]; exact sheet_pos nE' _ _ _ _
  refine ⟨E, E', range q, W, N32_1Fin.dense_dy.mono M.sites.dy, F, hu, eA, ⟨_, eP⟩, hw.1, hw.2, ?_, h1, h2, trc_conv M.sites M.geo, h3, h4, h5⟩
  intro v hv w hw' e
  exact DV.1.injOn hv hw' (congrArg (· + d.u) e)

/-- **The realization at the place of the target.** -/
theorem rzc_det (M : Mk d q L R a b) (h2K : 2 < d.k) (hw : Wo d.k (d.b.walls d.j)) (hc : d.clean) (S : Site d)
    (hwin : points (d.C.window d.z) = rm d.c d.u (d.c.through d.z)) (Rr : Rgd d.q (RT d.K d.q d.g))
    (hm : (upF d).projectsTo half (pt d.q) ((RT d.K d.q d.g).path.map (diskToHalf d.q)))
    (hwC : w ∈ points (d.C.window d.z)) {k' : ℝ} {E E' : ℂ → PlaneRay} {D : Set ℂ} {A P : Passage} (W : Rlu k' E E' D d.c w A P i x)
    (he : pt ((x.η (i.A (d.c.through d.z)))⁻¹ + w) = d.inC (pt 0)) : ∃ α Γ, Rzc d α Γ := by
  set c := d.c with hcd
  set u := d.u with hud
  set T := c.through d.z with hT
  set s₀ := i.A T with hs₀
  have hη : ∀ t, c.η t = u ↔ t = c.through u := fun t => by
    have := N36_2Fin.eta_iff M.geo b t; rwa [M.u] at this
  have hηw : ∀ t, c.η t = w ↔ t = c.through w := fun t => by
    have := W.lev.mark t
    rw [trc_through] at this
    rw [← this]; exact sub_eq_zero.symm
  have har : c.atArea := N36_2Fin.contour_area M.geo
  have hwT : w ∈ rm c u T := hwin ▸ hwC
  have huw : u ∈ rm c w T := by rw [← rm_eq hwT]; exact rm_self hwT
  have hTw : T < c.through w := not_le.1 fun h => rm_sub u T hwT ⟨_, h, (hηw _).2 rfl⟩
  have hrr : ∀ {t}, t ≤ T → rm c w t = rm c u t := fun h => (rm_eq (rm_anti u h hwT)).symm
  have e0 := trc_through c w
  have LA : LvP c u (Iic T) (Iic s₀) i.A := by
    refine ⟨?_, ?_, fun s hs => ?_, fun t ht s hs => ?_⟩
    · exact W.lev.cont.mono fun t ht => by rw [e0]; exact lt_of_le_of_lt ht hTw
    · exact W.lev.mono.mono fun t ht => by rw [e0]; exact lt_of_le_of_lt ht hTw
    · obtain ⟨t, ht, e⟩ := W.lev.onto s
      rw [e0] at ht
      rcases le_total t T with h | h
      · exact ⟨t, h, e⟩
      · have := W.lev.mono (by rw [e0]; exact hTw) (by rw [e0]; exact ht) h
        exact ⟨T, mem_Iic.2 le_rfl, le_antisymm (this.trans e.le) hs⟩
    · rw [N48_4Fin.lvl_rm W.lev (by rw [e0]; exact lt_of_le_of_lt ht hTw) (by rw [e0]; exact lt_of_le_of_lt hs hTw), rm_trc, hrr ht, hrr hs]
  obtain ⟨hTu, β, LB, eB, pB⟩ := clk_tgt M hc S hwin Rr hm s₀
  have HL := glue har hη hTu LA LB rfl eB
  set α : ℝ → ℝ := fun t => if t ≤ T then i.A t else β t with hα
  have α1 : ∀ {t}, t ≤ T → α t = i.A t := fun h => ite_eq_left h
  have α2 : ∀ {t}, T ≤ t → α t = β t := fun {t} h => by
    rcases h.eq_or_lt with rfl | h
    · rw [α1 le_rfl, eB]
    · exact ite_eq_right (not_le.2 h)
  -- the path
  set G₁ : ℝ → ℂ := fun s => Complex.exp (-x.tipLog s) + w - u with hG₁
  set G₂ : ℝ → ℂ := fun s => Mh d (Complex.exp (Complex.I * lc (RT d.K d.q d.g) (s - s₀).toNNReal)) with hG₂
  have eG : G₁ s₀ = G₂ s₀ := by
    have h1 := he.trans (Mh_start hc S Rr)
    have h2 := OnePoint.coe_injective h1
    show Complex.exp (-x.tipLog s₀) + w - u = Mh d (Complex.exp (Complex.I * lc _ (s₀ - s₀).toNNReal))
    rw [sub_self, Real.toNNReal_zero, Complex.exp_neg, W.exp_tip, h2, add_sub_cancel_right]
  have cG₁ : Continuous G₁ := ((Complex.continuous_exp.comp W.lift_cont.neg).add continuous_const).sub continuous_const
  have cG₂ : Continuous G₂ := (Mh_cont hc S).comp_continuous (Complex.continuous_exp.comp (continuous_const.mul
    ((lc_cont Rr.gen).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))))) fun s => lc_ball Rr _
  set G : ℝ → ℂ := fun s => if s ≤ s₀ then G₁ s else G₂ s with hG
  have cG : Continuous G := cG₁.if_le cG₂ continuous_id continuous_const fun s hs => by
    have : s = s₀ := hs
    rw [this]; exact eG
  have g1 : ∀ {s}, s ≤ s₀ → G s = G₁ s := fun h => ite_eq_left h
  have g2 : ∀ {s}, s₀ ≤ s → G s = G₂ s := fun {s} h => by
    rcases h.eq_or_lt with rfl | h
    · rw [g1 le_rfl, eG]
    · exact ite_eq_right (not_le.2 h)
  have g3 : ∀ r : ℝ≥0, G (s₀ + r) = Mh d (Complex.exp (Complex.I * lc (RT d.K d.q d.g) r)) := fun r => by
    rw [g2 (le_add_of_nonneg_right (NNReal.coe_nonneg r))]
    show Mh d (Complex.exp (Complex.I * lc _ (s₀ + r - s₀).toNNReal)) = _
    rw [add_sub_cancel_left, Real.toNNReal_coe]
  have hp : ∀ t, Inc (trc c u) α t → (trc c u).η t = G (α t) := by
    rintro t ⟨t1, t2⟩
    rw [trc_through] at t1 t2
    show c.η t - u = _
    rcases le_or_gt t T with h | h
    · have htw := lt_of_le_of_lt h hTw
      have hinc : i.increasingAt t := by
        refine ⟨by rw [W.dom, e0]; exact htw, ?_⟩
        rintro ⟨p, hp, r, hr, h1, h2, h3⟩
        rw [W.dom, e0] at hp hr
        have hpr := h1.trans h2
        have h4 : rm c w p = rm c w r := (rm_trc c w p r).1 ((N48_4Fin.lvl_rm W.lev (by rw [e0]; exact hp) (by rw [e0]; exact hr)).1 h3)
        have h5 : u ∈ rm c w r := by
          rcases le_total r T with h' | h'
          · exact rm_anti w h' huw
          · rw [← h4]; exact rm_anti w (h1.le.trans h) huw
        have h6 : r < c.through u := not_le.1 fun h' => rm_sub w r h5 ⟨_, h', (hη _).2 rfl⟩
        have h7 : u ∈ rm c w p := h4 ▸ h5
        refine t2 ⟨p, r, h1, h2, h6, (HL.same (by rw [trc_through]; exact hpr.trans h6) (by rw [trc_through]; exact h6)).2 ((rm_trc c u p r).2 ?_)⟩
        rw [← rm_eq h7, ← rm_eq h5, h4]
      have h1 := W.proj t hinc
      rw [W.eta t hinc.1] at h1
      have h2 : c.η t - w ≠ 0 := fun h' => htw.ne ((hηw t).1 (sub_eq_zero.1 h'))
      have h3 : invert (pt (c.η t - w)) = pt (c.η t - w)⁻¹ := by
        show (if c.η t - w = 0 then pole else _) = _
        rw [ite_eq_right h2]
      have h4 : (c.η t - w)⁻¹ = x.η (i.A t) := OnePoint.coe_injective (h3.symm.trans h1)
      rw [α1 h, g1 (LA.mono h (mem_Iic.2 le_rfl) h)]
      show _ = Complex.exp (-x.tipLog (i.A t)) + w - u
      rw [Complex.exp_neg, W.exp_tip, ← h4, inv_inv]; ring
    · obtain ⟨r, r1, r2⟩ := pB t h t1 fun ⟨p, y, y1, y2, y3, y4, e⟩ =>
        t2 ⟨p, y, y2, y3, y4, by rw [α2 y1, α2 (h.trans y3).le, e]⟩
      rw [α2 h.le, r1, g3, r2, add_sub_cancel_right]
  obtain ⟨Γ, c1, c2, c3, c4⟩ := exists_path HL cG hp
  refine ⟨α, Γ, rcu_of M hw HL (fun t ht => by rw [c2]; exact hp t ht) c1 c3 c4 h2K, fun t => ?_⟩
  rw [c2, show α (d.c.through d.z) = s₀ from α1 le_rfl]; exact g3 t

end IGBlueprint.Lib.N50_2Fin.LastZ
