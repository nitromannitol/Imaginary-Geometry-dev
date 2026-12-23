import IGBlueprint.Lib.N72_8FinGorHelCor
import IGBlueprint.Lib.N72_8FinGorCrnG

/-!
# Node 72.8: `GoCorner`

`goCorner`: two banks which are at a corner at the end of a common start go on together. Both edge walks are seen in the plane of the first one: the first in the identity, the second in
the conformal map `f⁻¹ ∘ f'` (`Edge.tw_ext`). There `look_go` with `twinStep` applies, and the chart `f` carries the result back to the banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead arc_run clean clean_value exists_loaded Loaded)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_7Fin (MovedTests movedTests_full edgeSteps edge_valid real_inj)

variable {C : Set Sample} {p : ConeProfile} {x : DiskPair} {X : Curve} {t t₀ h : ℝ} {f : SphereMap} {a : ℂ → ℝ} {A : Curve} {G : HField} {l v₀ w r : ℝ}
  {y : DiskPair} {Y : Curve} {v : ℝ} {f' : SphereMap} {a' : ℂ → ℝ} {A' : Curve} {G' : HField} {l' v₁ w' r' : ℝ}

theorem ball_real {u c ρ : ℝ} : (u : ℂ) ∈ ball (c : ℂ) ρ ↔ u ∈ Ioo (c - ρ) (c + ρ) := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The data on the two sides of the corner. -/
theorem edge_val {k h u u' : ℝ} (hu : u ≠ -1) (hu' : u' ≠ -1) (e : u < -1 ↔ u' < -1) : (clean (edgeSteps k h)).value u = (clean (edgeSteps k h)).value u' := by
  have h1 : ∀ {u : ℝ}, u ≠ -1 → u ∉ (edgeSteps k h).changes := fun hu h => hu (Finset.mem_singleton.1 h)
  rw [clean_value edge_valid (h1 hu), clean_value edge_valid (h1 hu')]
  show (if u < -1 then _ else _) = if u' < -1 then _ else _
  simp only [e]

/-- **Two edge walks with a common past.** -/
theorem edge_go (hk : flowing (dual p.K)) {GG : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
    {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {D : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside} (hC : Loaded (dual p.K) C GG Q D)
    (E : Edge C p x X t t₀ h f a A G l v₀ w r) (E' : Edge C p y Y v t₀ h f' a' A' G' l' v₁ w' r') (hX : X.Simple) (hY : Y.Simple) (ht : t < 1) (hv : v < 1)
    (hm : X.part 0 t = Y.part 0 v) {δ : ℝ} (hδ : 0 < δ) (hi : InjOn (localCoord coneProjection) (H ∩ ball (t₀ : ℂ) δ))
    (hB : base p x (win (H ∩ ball (t₀ : ℂ) δ)) = base p y (win (H ∩ ball (t₀ : ℂ) δ))) : Ahead X Y t v := by
  -- the radii
  obtain ⟨η₀, hη₀, g1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 ((E.lc_cont ((-1 : ℝ) : ℂ) (by simp)).eventually (isOpen_ball.mem_nhds (by
    rw [show localCoord f ((-1 : ℝ) : ℂ) = (t₀ : ℂ) by show value (f (realPt (-1))) = _; rw [E.at_]; rfl]; exact mem_ball_self hδ))))
  have hη : 0 < min η₀ 1 := lt_min hη₀ one_pos
  have hη1 : min η₀ 1 ≤ 1 := min_le_right _ _
  have g2 : ∀ z ∈ ball ((-1 : ℝ) : ℂ) (min η₀ 1), z ∈ H → localCoord f z ∈ ball (t₀ : ℂ) δ := fun z hz hzH => g1 z (ball_subset_ball (min_le_left _ _) hz) (by
    exact le_of_lt (show (0 : ℝ) < z.im from hzH))
  set η := min η₀ 1
  obtain ⟨ρ, φ, hρη, e, hφ1, key⟩ := E.tw_ext E' hX hY ht hv hm hη
  have hρ := e.pos
  have hfld := E.tw_fld E' (by linarith) hρη g2 hi hB e key
  have eφ : ∀ z ∈ ball ((-1 : ℝ) : ℂ) ρ, 0 ≤ z.im → φ z = tw f f' z := fun z hz h0 => e.eq z hz h0
  have hb1 : ((-1 : ℝ) : ℂ) ∈ ball ((-1 : ℝ) : ℂ) ρ := mem_ball_self hρ
  have φr : ∀ u : ℝ, (u : ℂ) ∈ ball ((-1 : ℝ) : ℂ) ρ → φ u = (((φ u).re : ℝ) : ℂ) := fun u hu => Complex.ext rfl (by
    rw [eφ u hu (by simp), (key u hu (by simp)).re (Complex.ofReal_im u), Complex.ofReal_im])
  have φlt : ∀ u : ℝ, (u : ℂ) ∈ ball ((-1 : ℝ) : ℂ) ρ → ((φ u).re < -1 ↔ u < -1) ∧ (-1 < (φ u).re ↔ -1 < u) := fun u hu => by
    have h1 := e.mono.lt_iff_lt (ball_real.1 hu) (ball_real.1 hb1)
    have h2 := e.mono.lt_iff_lt (ball_real.1 hb1) (ball_real.1 hu)
    simp only [hφ1, Complex.ofReal_re] at h1 h2
    exact ⟨h1, h2⟩
  have p1 : points (win (H ∩ ball ((-1 : ℝ) : ℂ) η)) = H ∩ ball ((-1 : ℝ) : ℂ) η := N61_3Fin.pts isOpen_ball
  have hW : win (H ∩ ball ((-1 : ℝ) : ℂ) η) ≤ hWin := N61_3Fin.win_sub isOpen_ball
  -- the piece of the second walk
  have e8 : ∀ᶠ s in 𝓝 v₁, A'.run s ∈ (fun z => pt z) '' ball ((-1 : ℝ) : ℂ) ρ := by
    refine (N17_2Window.continuous_run A').continuousAt.eventually ?_
    rw [E'.at_v]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ hb1)
  obtain ⟨d, hd, g3⟩ := Metric.eventually_nhds_iff_ball.1 (e8.and (Ioo_mem_nhds E'.hv.1 E'.hw.1))
  have g4 : ∀ s ∈ Icc (v₁ - d / 2) (v₁ + d / 2), A'.run s ∈ (fun z => pt z) '' ball ((-1 : ℝ) : ℂ) ρ ∧ s ∈ Ioo 0 w' := fun s hs => g3 s (by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith [hs.1, hs.2])
  set m' := v₁ - d / 2 with hm'
  set n' := v₁ + d / 2 with hn'
  have b1 : m' < v₁ := by linarith
  have b2 : v₁ < n' := by linarith
  have b3 : 0 < m' := (g4 m' ⟨le_rfl, by linarith⟩).2.1
  have b4 : n' < w' := (g4 n' ⟨by linarith, le_rfl⟩).2.2
  have b5 : n' ≤ 1 := b4.le.trans E'.hw.2.le
  have g5 : ∀ s ∈ Icc m' n', ∃ z ∈ ball ((-1 : ℝ) : ℂ) ρ, 0 ≤ z.im ∧ A'.run s = pt z := fun s hs => by
    obtain ⟨z, hz, h1⟩ := (g4 s hs).1
    refine ⟨z, hz, N27_4Fin.closure_half_im' (show pt z ∈ closure half by
      rw [show pt z = A'.run s from h1]; exact E'.chord.2.2 ⟨s, ⟨b3.le.trans hs.1, hs.2.trans b5⟩, rfl⟩), h1.symm⟩
  have hFc : ContinuousOn (lft φ) (A'.run '' Icc m' n') := sph_cont e.diff.continuousOn (by
    rintro _ ⟨s, hs, rfl⟩; obtain ⟨z, hz, -, h1⟩ := g5 s hs; exact ⟨z, hz, h1.symm⟩)
  have hFi : InjOn (lft φ) (A'.run '' Icc m' n') := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ h1
    obtain ⟨z, hz, -, h2⟩ := g5 s hs
    obtain ⟨z', hz', -, h3⟩ := g5 s' hs'
    rw [h2, h3] at h1 ⊢
    rw [e.inj hz hz' (OnePoint.coe_injective h1)]
  obtain ⟨Z₂, κ₂, c₂⟩ := exists_cut E'.simple (b1.trans b2) b3.le b5 hFc hFi
  -- the real points of the second walk before the corner
  have g6 : ∀ s ∈ Icc m' v₁, ∃ u : ℝ, (u : ℂ) ∈ ball ((-1 : ℝ) : ℂ) ρ ∧ A'.run s = realPt u ∧ lft φ (A'.run s) = realPt (φ u).re := fun s hs => by
    obtain ⟨u, -, h1⟩ := E'.on_line ⟨b3.le.trans hs.1, hs.2⟩
    obtain ⟨z, hz, -, h2⟩ := g5 s ⟨hs.1, hs.2.trans b2.le⟩
    obtain rfl : z = u := OnePoint.coe_injective (h2.symm.trans h1)
    refine ⟨u, hz, h1, ?_⟩
    rw [h1]; show pt (φ u) = pt _; rw [← φr u hz]
  obtain ⟨u', hu'b, hu', hu1⟩ := g6 m' ⟨le_rfl, b1.le⟩
  set u₁ := (φ u').re with hu₁
  have hu₁I : u₁ ∈ Ioc (-1 : ℝ) 0 := by
    have h1 : -1 < u' := by
      obtain ⟨u, hu, h1⟩ := E'.on_line ⟨b3.le, b1.le⟩
      obtain rfl := real_inj (hu'.symm.trans h1)
      refine lt_of_le_of_ne hu.1 fun h2 => b1.ne (E'.simple ⟨b3.le, by linarith⟩ ⟨by linarith [E'.hv.1], E'.hv.2.le⟩ ?_)
      rw [h1, E'.at_v, h2]
    refine ⟨(φlt u' hu'b).2.2 h1, ?_⟩
    have h2 := (key u' hu'b (by simp)).near
    rw [← eφ u' hu'b (by simp), φr u' hu'b] at h2
    linarith [(ball_real.1 h2).2]
  -- the piece of the first walk
  obtain ⟨m, hm0, hmu⟩ := E.line_at hu₁I
  obtain ⟨Z₁, κ₁, c₁⟩ := exists_cut (F := id) E.simple (hm0.2.trans E.hw.1) hm0.1 E.hw.2.le continuousOn_id (injOn_id _)
  obtain ⟨ε₁, L₁⟩ := E.mk_look (φ := fun z => z) (α := fun _ => 0) (ρ := η) (W := win (H ∩ ball ((-1 : ℝ) : ℂ) η)) (g := restrictField (win (H ∩ ball ((-1 : ℝ) : ℂ) η)) G)
    (ht := (clean (edgeSteps (dual p.K) h)).value) c₁ hm0.2 E.hw.1 (fun _ _ _ => rfl) hη differentiableOn_id (injOn_id _) (fun _ _ => rfl)
    (fun z hz hzH => ⟨hzH, by rw [p1]; exact ⟨hzH, hz⟩⟩) (fun u _ u' _ h => by simpa using h) rfl
    ⟨continuousOn_const, fun z _ => by rw [show deriv (fun z : ℂ => z) z = 1 from deriv_id z]; exact ⟨one_ne_zero, by simp [cis]⟩⟩ tendsto_const_nhds
    (by
      unfold coordField
      rw [show (fun _ : ℂ => -chi (dual p.K) * (0 : ℝ)) = fun _ => 0 from funext fun _ => mul_zero _]
      exact ((N21_2.pullAdd_id_restrict le_rfl _).trans (N21_2.restrictField_trans le_rfl hW G)).symm)
    (Eventually.of_forall fun u => by rw [Complex.ofReal_re])
  obtain ⟨ε₂, L₂⟩ := E'.mk_look (φ := φ) (W := win (H ∩ ball ((-1 : ℝ) : ℂ) η)) (g := restrictField (win (H ∩ ball ((-1 : ℝ) : ℂ) η)) G)
    (ht := (clean (edgeSteps (dual p.K) h)).value) c₂ b1 b2 (fun _ _ _ => rfl) hρ e.diff e.inj e.cj
    (fun z hz hzH => ⟨e.up z hz hzH, by
      have h0 : 0 ≤ z.im := le_of_lt hzH
      rw [p1]; exact ⟨e.up z hz hzH, by rw [eφ z hz h0]; exact (key z hz h0).near⟩⟩) e.mono hφ1 e.lift
    (by simpa using e.lim (-1) hb1) hfld (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (show -1 - ρ < -1 by linarith) (show -1 < -1 + ρ by linarith))] with u hu hub
      obtain ⟨h1, h2⟩ := φlt u (ball_real.2 hub)
      refine edge_val hu (fun h3 => ?_) h1.symm
      rcases lt_or_gt_of_ne (show u ≠ -1 from hu) with h4 | h4
      · linarith [h1.2 h4]
      · linarith [h2.2 h4])
  have s1 : Z₁.part 0 (κ₁ v₀) = linePiece u₁ (-1) := E.start_line c₁ hm0.2 E.hw.1 (fun s hs => by
    obtain ⟨u, -, h1⟩ := E.on_line ⟨hm0.1.trans hs.1, hs.2⟩; exact ⟨u, h1⟩) hmu E.at_v
  have s2 : Z₂.part 0 (κ₂ v₁) = linePiece u₁ (-1) := E'.start_line c₂ b1 b2 (fun s hs => by obtain ⟨u, -, -, h1⟩ := g6 s hs; exact ⟨_, h1⟩) hu1 (by
    rw [E'.at_v]; show pt (φ ((-1 : ℝ) : ℂ)) = _; rw [hφ1]; rfl)
  obtain ⟨q, hq, q', hq', h1⟩ := look_go twinStep hk hC c₁.simple c₂.simple (s1.trans s2.symm) L₁ L₂
  -- back to the banks
  have back : ∀ {B : Curve} {m n : ℝ} {F : SphereMap} {Z : Curve} {κ : ℝ → ℝ} (c : Cut B m n F Z κ) {o q : ℝ}, o ∈ Ioo m n → q ∈ Ioc (κ o) 1 →
      ∃ s ∈ Ioc o n, Z.part (κ o) q = (B.part o s).map F := fun {B m n F Z κ} c {o q} ho hq => by
    have := intermediate_value_Icc ho.2.le (c.cont.mono (Icc_subset_Icc ho.1.le le_rfl))
    rw [c.one] at this
    obtain ⟨s, hs, rfl⟩ := this ⟨hq.1.le, hq.2⟩
    exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => by rw [h] at hq; exact lt_irrefl _ hq.1, hs.2⟩, c.part o (Ioo_subset_Icc_self ho) s hs⟩
  obtain ⟨s, hs, h2⟩ := back c₁ ⟨hm0.2, E.hw.1⟩ hq
  obtain ⟨s', hs', h3⟩ := back c₂ ⟨b1, b2⟩ hq'
  obtain ⟨o, ho, h4⟩ := E.push hX hs
  obtain ⟨o', ho', h5⟩ := E'.push hY ⟨hs'.1, hs'.2.trans b4.le⟩
  refine ⟨o, ho, o', ho', ?_⟩
  have h6 : A.part v₀ s = (A'.part v₁ s').map (lft φ) := by rw [← h3, ← h1, h2, N1_1.map_id]
  have hv0 := E'.hv.1.le
  have hs1 : s' ≤ 1 := hs'.2.trans b5
  have htr : (A'.part v₁ s').trace = A'.run '' Icc v₁ s' := N15_1.trace_part A' hv0 hs'.1.le hs1
  have hin : ∀ q ∈ (A'.part v₁ s').trace, ∃ z ∈ ball ((-1 : ℝ) : ℂ) ρ, 0 ≤ z.im ∧ q = pt z := fun q hq => by
    rw [htr] at hq; obtain ⟨τ, hτ, rfl⟩ := hq
    exact g5 τ ⟨b1.le.trans hτ.1, hτ.2.trans hs'.2⟩
  have hc1 : ContinuousOn (lft φ) (A'.part v₁ s').trace := hFc.mono (by rw [htr]; exact image_mono (Icc_subset_Icc b1.le hs'.2))
  have hc2 : ContinuousOn f (lft φ '' (A'.part v₁ s').trace) := E.cont.mono (by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, h0, rfl⟩ := hin q hq
    show pt (φ z) ∈ _
    rw [eφ z hz h0]; exact cl_up (key z hz h0).im)
  rw [h4, h5, h6, N67_1Fin.map_map' hc1 hc2]
  have hAcl : ∀ τ ∈ Icc (0 : ℝ) 1, A'.run (v₁ + (s' - v₁) * τ) ∈ (A'.part v₁ s').trace := fun τ hτ => by
    rw [htr]; exact ⟨_, N47_2Fin.aff_mem hs'.1.le hτ, rfl⟩
  have hcA : ContinuousOn (fun τ => A'.run (v₁ + (s' - v₁) * τ)) unitInterval := ((N17_2Window.continuous_run A').comp (by fun_prop)).continuousOn
  have hsub : (fun τ => A'.run (v₁ + (s' - v₁) * τ)) '' unitInterval ⊆ (A'.part v₁ s').trace := by rintro _ ⟨τ, hτ, rfl⟩; exact hAcl τ hτ
  have hcl : (A'.part v₁ s').trace ⊆ closure half := fun q hq => by obtain ⟨z, -, h0, rfl⟩ := hin q hq; exact cl_up h0
  refine (N47_2Fin.map_ofFun hcA ((hc2.comp hc1 (mapsTo_image _ _)).mono hsub)).trans (Eq.trans ?_ (N47_2Fin.map_ofFun hcA ((E'.cont.mono hcl).mono hsub)).symm)
  refine N1_2.ofFun_congr fun τ hτ => ?_
  obtain ⟨z, hz, h0, h7⟩ := hin _ (hAcl τ hτ)
  show f (lft φ (A'.run (v₁ + (s' - v₁) * τ))) = f' (A'.run (v₁ + (s' - v₁) * τ))
  rw [h7]
  show f (pt (φ z)) = _
  rw [eφ z hz h0]; exact (key z hz h0).eq

/-- **`GoCorner`.** -/
theorem goCorner : GoCorner := by
  intro p hp _
  have hk := N47_2Fin.dual_flowing hp.1
  obtain ⟨C, hC, GG, Q, D, hL⟩ := exists_loaded hk.1
  refine ⟨MovedTests (hitWalk C (dual p.K)) (dual p.K), movedTests_full hk (hitStep p.K hp.1 C hC), ?_⟩
  rintro x y s X Y hX - hY - U e t ht v hv ⟨-, -, t₀, Φ, U₁, a, h, G, hc⟩ ⟨-, -, t₁, Φ', U₂, a', h', G', hc'⟩ e1 ⟨z, hz, hzt⟩ hU
  obtain ⟨f, a, A, G, l, v₀, w, r, E⟩ := edge_of hc
  obtain ⟨f', a', A', G', l', v₁, w', r', E'⟩ := edge_of hc'
  obtain rfl : t₁ = t₀ := real_inj (by rw [← E'.corner, ← E.corner]; exact (arc_run e1).2.symm)
  obtain rfl := E.data_eq E'
  obtain rfl : z = t₁ := real_inj (hzt.trans E.corner)
  have hz : z ≠ 0 := hz
  rw [← hzt, show realPt z = pt (z : ℂ) from rfl, cone_val (Complex.ofReal_ne_zero.2 hz)] at hU
  obtain ⟨o, ho, e2⟩ := hU
  obtain rfl : o = Complex.exp (coverTurn (z : ℂ)) := OnePoint.coe_injective e2
  obtain ⟨δ, hδ, hi, hb⟩ := exists_ball hz U.isOpen ho
  exact edge_go hk hL E E' hX hY ht.2 hv.2 e1 hδ hi (base_eq (U := U ⊓ dWin) inf_le_right e hi fun o ho => ⟨(hb o ho.2).2, cone_disk ho.1⟩)

end IGBlueprint.Lib.N72_8Fin
