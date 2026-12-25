import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.S28Graph
import IGBlueprint.S28Returns

/-!
# Theorem 1.9 (arXiv 1302.4738) for two flow lines which both start at the singularity

`cone_apex_no_crossing`: two flow lines from `0` of one field, at any two angles and coupled in any
way, have no crossing. `crossing_cone_apex` is the bound of the printed theorem.

In the plane this is the ordering of the lifts of node 29.2: the two lines are two lines of one
grid, ordered by height. In a general window the two stopped lines are read from one local field
(`ae_carry`), so both are stopped lines of one plane field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_1Fin

/-- Two lines of a grid do not cross after projection. -/
private theorem grid_cross {r : ℝ} {T : Set ℝ} {p : ℝ → ℝ → ℂ} (G : Grid r T p) {τ τ' : ℝ}
    (hτ : τ ∈ T) (hτ' : τ' ∈ T) (s u : ℝ) : ¬ XP (ex (p τ)) (ex (p τ')) s u := by
  rintro ⟨h0, h⟩
  obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (p τ' u) = Complex.exp (p τ s) from h0.symm)
  have h1 : p (τ + i * r) s = p τ' u := by
    rw [G.shift τ hτ, deck_eq, hi]; push_cast; ring
  have hm := G.mem τ hτ i
  have hex : ex (p (τ + i * r)) = ex (p τ) := funext fun s => by
    show Complex.exp _ = _
    rw [G.shift τ hτ, Lib.N29_1.exp_deck]; rfl
  obtain ⟨e, F, hF, hs⟩ := h
  refine no_cross_of_side (z := 0) (G.line _ hm) (G.line τ' hτ').cont h1 ?_
    ⟨e, F, by rw [prj_zero, hex]; exact hF, by rw [prj_zero]; exact hs⟩
  have h2 := (G.line τ' hτ').subset_closure_sides
  rcases le_total (τ + i * r) τ' with h3 | h3
  · exact Or.inl fun q hq => closure_mono (G.up hm hτ' h3) (h2 hq).1
  · exact Or.inr fun q hq => closure_mono (G.mono _ hτ' _ hm h3) (h2 hq).2

/-- In the plane the two conic rays of any two angles do not cross. -/
private theorem ae_plane_nocross {p : Seed} {Φ : WPField p.r → PlaneRay} (hp : p.good)
    (hk : p.q < 4) (h29 : Frozen29_2) (hΦ : PlaneVersion p Φ) (θ θ' : ℝ) :
    ∀ᵐ H ∂plaw p, ∀ s t, ¬ XP (pos (con Φ θ H) 0) (pos (con Φ θ' H) 0) s t := by
  choose S hS using fun α => exists_smp hp hk hΦ α
  set T := Hts p (θ * p.σ) (θ' * p.σ) with hTd
  have hθ : θ * p.σ ∈ T := mem_hts₀ _ _
  have hθ' : θ' * p.σ ∈ T := by
    have h := mem_hts (p := p) (θ * p.σ) (θ' * p.σ) 0 0
    rwa [Int.cast_zero, zero_mul, zero_mul, add_zero, add_zero] at h
  filter_upwards [ae_grid h29 hp hk hΦ hS (hts_countable p (θ * p.σ) (θ' * p.σ))
      fun t ht n => hts_add ht n,
    ae_con hp hk hΦ (ang p (θ * p.σ)), (hS (ang p (θ * p.σ))).seq,
    ae_con hp hk hΦ (ang p (θ' * p.σ)), (hS (ang p (θ' * p.σ))).seq]
    with H hG h1 h2 h3 h4 s t
  have h := grid_cross hG hθ hθ' s t
  rwa [ex_pl h1 h2, ex_pl h3 h4, con_ang hp hk, con_ang hp hk] at h

/-- The reading of a stopped ray depends on the local field only up to the period. -/
private theorem reduce_shift_congr {r c : ℝ} {W : Window} {f g : Fld W} (h : fieldCongr r f g) :
    reduceField r (shift f c) = reduceField r (shift g c) := by
  obtain ⟨j, hj⟩ := h
  refine Quot.sound ⟨j, ?_⟩
  rw [hj, Lib.N25_2Pin.shift_shift, Lib.N25_2Pin.shift_shift, add_comm]

/-- Up to a live time a ray is, locally, any plane ray which has the same stopped trace. -/
private theorem germ_ray {p : Seed} {θ : ℝ} {U : Window} {γ : Ray} (hrg : Rg p (around U 0) γ)
    (hfi : Fine (around U 0) γ) {v : ℝ} (hv : v ∈ Lib.N25_6Fin.Alive (around U 0) γ)
    {c : Finset (ℕ × ℕ)} (h0 : (0 : ℂ) ∈ points (cw c))
    (hcU : ∀ w ∈ points (cw c), w ∈ points (around U 0))
    (hpast : ∀ q ≤ v, Lib.N25_6Fin.posAt (around U 0) γ q ∈ points (cw c))
    (hc : IsConnected (points (cw c))) :
    ∃ a, Pr (cw a) (cw c) ∧ ∀ e : PlaneRay, Lib.N28_4Fin.Nice e →
      (Ray.stop (around U 0) (cw a) γ).exitPath (cw a) = e.exitPath (cw a) →
      ∃ v', Germ (Passage.fromRay U 0 γ p θ).pos (pos e 0) v v' := by
  have hloc : ∀ s ∈ Lib.N25_6Fin.Alive (around U 0) γ,
      LocArc (Lib.N25_6Fin.posAt (around U 0) γ) s := fun s hs => by
    have h1 := locArc_of ((hfi.isPath (p := p) (θ := θ) (j := 0)).arc s hs)
    refine LocArc.shiftBy h1 0 ?_
    filter_upwards [(isOpen_alive hfi.walks).mem_nhds hs] with r hr
    rw [hfi.pos_eq hr, add_zero, add_zero]
  obtain ⟨a, b, hP, hb, T, hvT, hTA, hst, hη⟩ :=
    stop_in hrg hfi hv hloc (cw c).isOpen hcU h0 hpast
  have hP' : Pr (cw a) (cw c) := ⟨hP.1, hP.2.1, hc,
    ⟨compact_cw a, hP.2.2.2.1.2.trans (subset_closure.trans hb)⟩, compact_cw c⟩
  refine ⟨a, hP', fun e he hpath => ?_⟩
  have hs' := stp_of_nice he (cw a)
  obtain ⟨g, hg⟩ := iso_of_prefix hst.geo hs'.geo hst.arc hs'.arc
    (hst.pre.trans (hpath.trans hs'.pre.symm))
  refine ⟨_, germ_of_iso g (fun r => ?_) ⟨v, hvT.le⟩ hvT⟩
  rw [hfi.pos_eq (low_alive hTA r.2), ← hη r r.2]
  show e.η (g r) + 0 = _
  rw [hg r]

/-- **Two flow lines which both start at the singularity, with any two angles, do not cross.** -/
theorem cone_apex_no_crossing (k α : ℝ) (hk : flowing k) (ha : -chi k < α) (β : ℝ) (b : Background) :
    let p := Seed.flow k α β
    b.fits p → 0 ∈ points b.U →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U)
        (θ θ' : ℝ) (γ γ' : Ω → Ray), IsProbabilityMeasure P → HasLawOn P h b.law →
        RaySample b p P 0 θ h γ → RaySample b p P 0 θ' h γ' →
          ∀ᵐ x ∂P, (Passage.fromRay b.U 0 (γ x) p θ).crossPairs
            (Passage.fromRay b.U 0 (γ' x) p θ') = ∅ := by
  intro p hb h₀ Ω _ P h θ θ' γ γ' _ hh hs hs'
  obtain ⟨hp, -, hgraph, ⟨Φ, hΦ⟩, -⟩ := IGBlueprint.n28_3 k α β hk ha
  have hp : p.good := hp
  have hq : p.q < 4 := hk.2
  have hgraph : PlaneGraph p := hgraph
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : WPField p.r → PlaneRay, PlaneVersion p Φ := ⟨Φ, hΦ⟩
  have h29 : Frozen29_2 := Lib.N29_2Closed.n29_2_of @frozen27_5 @IGBlueprint.n28_2
  -- the plane maps which read a stopped ray from the local field
  have hread : ∀ a c : Finset (ℕ × ℕ), ∃ G : ModField (cw c) p.r → Curve,
      Pr (cw a) (cw c) → ∀ᵐ x ∂entrance p, G (x.2.part (cw c)) = x.1.exitPath (cw a) := by
    intro a c
    by_cases h : Pr (cw a) (cw c)
    · obtain ⟨-, G, -, hG⟩ := Lib.N22_1Local.planeLocal_of_inside hp h.1 h.2.2.2.1 hgraph
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => default, fun h' => absurd h' h⟩
  choose G hG using hread
  -- the good plane fields
  set Q : PlaneField → Prop := fun H =>
    (∀ s t, ¬ XP (pos (con Φ θ H) 0) (pos (con Φ θ' H) 0) s t) ∧
    Lib.N28_4Fin.Nice (con Φ θ H) ∧ Lib.N28_4Fin.Nice (con Φ θ' H) ∧
    ∀ a c, Pr (cw a) (cw c) → ∀ φ ∈ ({θ, θ'} : Set ℝ),
      G a c (reduceField p.r (shift (restrictField (cw c) H) (φ * p.σ))) =
        (con Φ φ H).exitPath (cw a) with hQd
  have hQ : ∀ᵐ H ∂plaw p, Q H := by
    have h1 : ∀ φ : ℝ, ∀ᵐ H ∂plaw p, ∀ a c, Pr (cw a) (cw c) →
        G a c (reduceField p.r (shift (restrictField (cw c) H) (φ * p.σ))) =
          (con Φ φ H).exitPath (cw a) := fun φ => by
      refine ae_all_iff.2 fun a => ae_all_iff.2 fun c => ?_
      by_cases h : Pr (cw a) (cw c)
      · have h2 := ae_read hp hΦ 0 (φ * p.σ)
          (Q := fun x => G a c (x.2.part (cw c)) = x.1.exitPath (cw a)) (hG a c h)
        refine h2.mono fun H h3 _ => ?_
        have e : restrictField (cw c) (moveField ⊤ 0 (φ * p.σ) H) =
            shift (restrictField (cw c) H) (φ * p.σ) := by
          rw [move_zero (le_refl ⊤), Lib.N25_2.restrictField_shift, restrict_self]
        change G a c ((nf p.r 0 (φ * p.σ) H).part (cw c)) = (con Φ φ H).exitPath (cw a) at h3
        rwa [part_nf (Lib.N29_12Fin.r_pos hp), e] at h3
      · exact ae_of_all _ fun _ h' => absurd h' h
    filter_upwards [ae_plane_nocross hp hq h29 hΦ θ θ', ae_con hp hq hΦ θ, ae_con hp hq hΦ θ',
      h1 θ, h1 θ'] with H a1 a2 a3 a4 a5
    refine ⟨a1, a2, a3, fun a c h φ hφ => ?_⟩
    rcases hφ with rfl | rfl
    · exact a4 a c h
    · exact a5 a c h
  filter_upwards [ae_carry hp hq hΦ hb (θ := θ) hQ hh hs, ae_carry hp hq hΦ hb (θ := θ') hQ hh hs',
    ae_rg_one hp hb hs, ae_rg_one hp hb hs',
    ae_fine Lib.N22_1Fin.n22_1_of Lib.N23_1Fin.n23_1 hp hq hb hs,
    ae_fine Lib.N22_1Fin.n22_1_of Lib.N23_1Fin.n23_1 hp hq hb hs'] with x N1 N2 hrg hrg' hfi hfi'
  · refine eq_empty_of_forall_notMem ?_
    rintro ⟨s, t⟩ hcr
    have hs₀ : s ∈ Lib.N25_6Fin.Alive (around b.U 0) (γ x) := by
      obtain ⟨-, ⟨⟨d, hd, hI, -⟩, -, -⟩, -⟩ := hcr
      exact hI ⟨by linarith, by linarith⟩
    have ht₀ : t ∈ Lib.N25_6Fin.Alive (around b.U 0) (γ' x) := by
      obtain ⟨-, ⟨-, ⟨d, hd, hI, -⟩, -⟩, -⟩ := hcr
      exact hI ⟨by linarith, by linarith⟩
    have hU0 : ∀ w ∈ points (around b.U 0), w ∈ points b.U := fun w hw => by
      have := mem_around.1 hw; rwa [add_zero] at this
    have h0U : ∀ w ∈ points b.U, w ∈ points (around b.U 0) := fun w hw =>
      mem_around.2 (by rwa [add_zero])
    -- one window which contains both traces up to the two times
    have htr : ∀ δ : Ray, Rg p (around b.U 0) δ → Fine (around b.U 0) δ →
        ∀ v ∈ Lib.N25_6Fin.Alive (around b.U 0) δ, ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧
          (0 : ℂ) ∈ K ∧ K ⊆ points b.U ∧
          ∀ q ≤ v, Lib.N25_6Fin.posAt (around b.U 0) δ q ∈ K := by
      intro δ hr hf v hv
      obtain ⟨n, -, -, hpos⟩ := hf.at_live hv
      refine ⟨(δ n).trace v, (hr.adm n).compact_trace v,
        connected_trace (hr.adm n).tendsto (hr.adm n).continuous_η v, mem_insert _ _, ?_,
        fun q hq => by rw [hpos q hq]; exact mem_insert_of_mem _ ⟨q, hq, rfl⟩⟩
      rintro _ (rfl | ⟨q, hq, rfl⟩)
      · exact h₀
      · have hqA : q ∈ Lib.N25_6Fin.Alive (around b.U 0) δ := low_alive hv hq
        rw [← hpos q hq]
        exact hU0 _ (hf.walks.pos_mem hqA)
    obtain ⟨K, hK, hKc, hK0, hKU, hKp⟩ := htr (γ x) hrg hfi s hs₀
    obtain ⟨K', hK', hKc', hK0', hKU', hKp'⟩ := htr (γ' x) hrg' hfi' t ht₀
    obtain ⟨c, hc1, hc2, hc3⟩ := window_of b.U.isOpen (hK.union hK')
      ⟨⟨0, Or.inl hK0⟩, hKc.isPreconnected.union 0 hK0 hK0' hKc'.isPreconnected⟩
      (union_subset hKU hKU')
    have hcU : ∀ w ∈ points (cw c), w ∈ points (around b.U 0) := fun w hw =>
      h0U w (hc3.2 (subset_closure hw))
    obtain ⟨a, hP, g1⟩ := germ_ray (p := p) (θ := θ) hrg hfi hs₀ (hc1 (Or.inl hK0)) hcU
      (fun q hq => hc1 (Or.inl (hKp q hq))) hc2
    obtain ⟨a', hP', g2⟩ := germ_ray (p := p) (θ := θ') hrg' hfi' ht₀ (hc1 (Or.inl hK0)) hcU
      (fun q hq => hc1 (Or.inr (hKp' q hq))) hc2
    -- one plane field for both
    obtain ⟨H, hH, hf, hpath⟩ := N1 a c hP hc3
    obtain ⟨H', hH', hf', hpath'⟩ := N2 a' c hP' hc3
    have hsame : (Ray.stop (around b.U 0) (cw a') (γ' x)).exitPath (cw a') =
        (con Φ θ' H).exitPath (cw a') := by
      rw [hpath', ← hH'.2.2.2 a' c hP' θ' (Or.inr rfl), ← hH.2.2.2 a' c hP' θ' (Or.inr rfl),
        reduce_shift_congr (fc_trans (fc_symm hf') hf)]
    obtain ⟨s', G1⟩ := g1 _ hH.2.1 hpath
    obtain ⟨t', G2⟩ := g2 _ hH.2.2.1 hsame
    exact hH.1 s' t' ((XP.of_cross hcr).germ G1 G2)

/-- Theorem 1.9 for two flow lines which both start at the singularity, with any two angles: the
number of crossings is bounded by a constant which depends on `κ` and `α` only, as printed. No node
states this case, and no value of the constant is claimed. -/
theorem crossing_cone_apex (k α : ℝ) (hk : flowing k) (ha : -chi k < α) :
    ∃ C : ℕ, ∀ (β : ℝ) (b : Background),
      let p := Seed.flow k α β
      b.fits p → 0 ∈ points b.U →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U)
          (θ θ' : ℝ) (γ γ' : Ω → Ray), IsProbabilityMeasure P → HasLawOn P h b.law →
          RaySample b p P 0 θ h γ → RaySample b p P 0 θ' h γ' →
            ∀ᵐ x ∂P, ((Passage.fromRay b.U 0 (γ x) p θ).crossPairs
              (Passage.fromRay b.U 0 (γ' x) p θ')).encard ≤ (C : ℕ∞) := by
  refine ⟨0, fun β b => ?_⟩
  intro p hb h₀ Ω _ P h θ θ' γ γ' hP hh hs hs'
  filter_upwards [cone_apex_no_crossing k α hk ha β b hb h₀ P h θ θ' γ γ' hP hh hs hs'] with x hx
  rw [hx]
  simp

end IGBlueprint.PrintedIV
