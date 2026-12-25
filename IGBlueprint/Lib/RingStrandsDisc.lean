import IGBlueprint.Lib.RingStrandsDef
import IGBlueprint.Lib.N31_1FinN5Loc

/-!
# Piece 2: in one disc the lines are those of a plane field

`discTransfer : DiscTransfer`. First `windowTransfer`: for a connected window `W` compactly inside the domain, one plane
field gives the lines of all seeds in `W`, up to their exits from `W`. The proof is that of `exitTransfer`
(node 31.1) with two changes: the windows are `W` and a slightly larger one, seen from the seed, in place of two discs; and
the conclusion keeps the whole path up to the exit, not only the exit point. The disc is then the case `W = ballWin o (4 * s)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- A connected window compactly inside `U` lies compactly inside a larger connected window which does so too. -/
theorem exists_window_between {W U : Window} (hW : IsConnected (points W)) (h : insideCompactly W U) :
    ∃ O : Window, IsConnected (points O) ∧ insideCompactly W O ∧ insideCompactly O U := by
  obtain ⟨δ, hδ, hsub⟩ := h.1.exists_cthickening_subset_open U.isOpen h.2
  have hO : IsOpen (thickening δ (points W)) := isOpen_thickening
  have hWO : closure (points W) ⊆ thickening δ (points W) := closure_subset_thickening hδ _
  have hcl : closure (thickening δ (points W)) ⊆ cthickening δ (closure (points W)) :=
    (closure_thickening_subset_cthickening δ _).trans (cthickening_subset_of_subset δ subset_closure)
  have hc : IsCompact (closure (thickening δ (points W))) :=
    h.1.cthickening.of_isClosed_subset isClosed_closure hcl
  refine ⟨win (thickening δ (points W)), ?_⟩
  have e : points (win (thickening δ (points W))) = thickening δ (points W) := hO.interior_eq
  refine ⟨?_, ⟨h.1, by rw [e]; exact hWO⟩, ⟨by rw [e]; exact hc, by rw [e]; exact hcl.trans hsub⟩⟩
  rw [e]
  have h1 : thickening δ (points W) = ⋃ x ∈ points W, ball x δ := thickening_eq_biUnion_ball
  refine ⟨hW.nonempty.mono (subset_closure.trans hWO), ?_⟩
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  rw [h1, mem_iUnion₂] at ha hb
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, hby⟩ := hb
  refine ⟨ball x δ ∪ points W ∪ ball y δ, ?_, Or.inl (Or.inl hax), Or.inr hby, ?_⟩
  · refine union_subset (union_subset ?_ (subset_closure.trans hWO)) ?_
    · rw [h1]; exact subset_biUnion_of_mem (u := fun x => ball x δ) hx
    · rw [h1]; exact subset_biUnion_of_mem (u := fun x => ball x δ) hy
  · refine IsPreconnected.union y (Or.inr hy) (mem_ball_self hδ) ?_ (convex_ball _ _).isPreconnected
    exact IsPreconnected.union x (mem_ball_self hδ) hx (convex_ball _ _).isPreconnected hW.isPreconnected

theorem compact_around {U : Window} {z : ℂ} (h : IsCompact (closure (points U))) :
    IsCompact (closure (points (around U z))) := by
  refine (h.image (continuous_id.sub continuous_const : Continuous fun w : ℂ => w - z)).of_isClosed_subset
    isClosed_closure (closure_minimal (fun w hw => ?_) (h.image (continuous_id.sub continuous_const)).isClosed)
  exact ⟨w + z, subset_closure (mem_around.1 hw), add_sub_cancel_right w z⟩

theorem inside_around_of {W U : Window} {z : ℂ} (h : insideCompactly W U) :
    insideCompactly (around W z) (around U z) := by
  refine ⟨compact_around h.1, fun w hw => mem_around.2 (h.2 ?_)⟩
  have h1 : MapsTo (fun v : ℂ => v + z) (points (around W z)) (points W) := fun v hv => mem_around.1 hv
  exact h1.closure (continuous_id.add continuous_const) hw

theorem connected_around {W : Window} {z : ℂ} (h : IsConnected (points W)) :
    IsConnected (points (around W z)) := by
  have e : points (around W z) = (fun w : ℂ => w - z) '' points W := by
    ext w
    rw [mem_around]
    exact ⟨fun hw => ⟨w + z, hw, add_sub_cancel_right w z⟩, fun ⟨v, hv, e⟩ => by
      rw [← e]; simpa using hv⟩
  rw [e]
  exact h.image _ (continuous_id.sub continuous_const).continuousOn

/-- The two windows seen from a seed in `W`. -/
theorem windows_around {W O : Window} {z : ℂ} (hz : z ∈ points W) (hW : IsConnected (points W))
    (hO : IsConnected (points O)) (h : insideCompactly W O) (hOc : IsCompact (closure (points O))) :
    Pr (around W z) (around O z) :=
  ⟨mem_around.2 (by rwa [zero_add]), connected_around hW, connected_around hO, inside_around_of h,
    compact_around hOc⟩

/-- A proper ray with the stopped trace of `e` follows `e` up to the exit. -/
theorem follows_of_match {p : Seed} {U V : Window} {z : ℂ} {g : Ray} {e : PlaneRay} (hg : Rg p (around U z) g)
    (hn : Nice e) (h1 : (0 : ℂ) ∈ points V) (hV : insideCompactly V (around U z))
    (he : (Ray.stop (around U z) V g).exitPath V = e.exitPath V) :
    ∀ s ≤ e.exitTime V, Ray.live (around U z) g s ∧ Ray.atPoint U z g s = e.η s + z := by
  obtain ⟨n, hn'⟩ := N25_1Fin.exists_level hg.ex hV
  have hsub := subset_closure.trans hn'
  rw [hg.stop_eq h1 hV hsub] at he
  have ha := (hg.adm n).restrict h1 hsub
  have hT := (hg.adm n).exitTime_restrict h1 hsub
  have hle := (hg.adm n).le_exit h1 hsub
  have hga := ha.2.1.1
  have hge : e.geometricTo (e.exitTime V) := (hn.full.can.2 _).1
  have hT1 := (N26_1Fin.match_time hga hge he le_rfl).1
  have hT2 := (N26_1Fin.match_time hge hga he.symm le_rfl).1
  have hTe : (g n).exitTime V = e.exitTime V := hT.symm.trans (le_antisymm hT1 hT2)
  have hη : ∀ s ≤ e.exitTime V, (g n).η s = e.η s := fun s hs => by
    have h2 := (N26_1Fin.match_time hge hga he.symm hs).2
    rw [h2]
    show _ = (g n).η (min ((g n).exitTime V) s)
    rw [hTe, min_eq_right hs]
  have hw := walks_of_rg hg
  intro s hs
  refine ⟨⟨n, (hs.trans hTe.ge).trans hle⟩, ?_⟩
  rw [← hη s hs]
  show N25_6Fin.posAt (around U z) g s + z = _
  rw [(hw.read (n := n) ((hs.trans hTe.ge).trans hle)).2]

/-- The exit of a plane ray from `W`, in positions. -/
theorem leaves_window {e : PlaneRay} {z : ℂ} {W : Window} (hn : Nice e) (hz : z ∈ points W)
    (hW : IsCompact (closure (points W))) :
    pos e z (e.exitTime (around W z)) ∉ points W ∧ ∀ s < e.exitTime (around W z), pos e z s ∈ points W := by
  have h1 : (0 : ℂ) ∈ points (around W z) := mem_around.2 (by rwa [zero_add])
  have h2 := hn.full.lv _ h1 (compact_around hW)
  exact ⟨fun h => h2.1 (mem_around.2 h), fun s hs => mem_around.1 (h2.2 s hs)⟩

/-- The stopped trace of the plane ray is read from the field in `O`. -/
theorem ae_plane_window (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ)
    {z : ℂ} {W O : Window} (h : Pr (around W z) (around O z)) :
    ∀ᵐ g ∂plaw (sd k), lg hk hG (around W z) (around O z)
      (reduceField (sd k).r (moveField (around O z) z (θ * (sd k).σ) (restrictField O g))) =
        (ray F θ z g).exitPath (around W z) := by
  have h1 := ae_read (good hk) hF z (θ * (sd k).σ) (Q := fun x => lg hk hG (around W z)
    (around O z) (x.2.part (around O z)) = x.1.exitPath (around W z)) (ae_lg hk hG h)
  filter_upwards [h1] with g hg
  rw [part_nf (N21_2.seed_r_pos (good hk)), move_restrict (maps_top z) around_maps le_top le_top] at hg
  exact hg

/-- The stopped trace of the ray in a proper window is read from the field in `O` by the same map. -/
theorem ae_proper_window (hk : flowing k) (hG : PlaneGraph (sd k)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {m : ℂ → ℝ} (hU : U ≠ ⊤) (h1 : Greenian U) (h2 : Harmonic (points U) m) (h3 : IsConnected (points U))
    (θ : ℝ) {z : ℂ} {h : Ω → Fld U} {γ : Ω → Ray} (hs : RaySample (.proper U m) (sd k) P z θ h γ)
    {W O : Window} (hz : z ∈ points W) (hW : IsConnected (points W)) (hO : IsConnected (points O))
    (hWO : insideCompactly W O) (hOU : insideCompactly O U) :
    ∀ᵐ x ∂P, Rg (sd k) (around U z) (γ x) ∧
      lg hk hG (around W z) (around O z)
        (reduceField (sd k).r (moveField (around O z) z (θ * (sd k).σ) (restrictField O (h x)))) =
        (Ray.stop (around U z) (around W z) (γ x)).exitPath (around W z) := by
  obtain ⟨hzU, -, hs⟩ := hs
  have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd k).σ) (h x)))
      (maximal (sd k) (around U z) fun w => m (w + z) + θ * (sd k).σ) :=
    Eq.mp (ite_eq_right (c := U = ⊤) hU) hs
  have hV := N30_2Around.properData_around (θ * (sd k).σ) h1 hU h3 h2 hzU
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hV
  have hP := windows_around hz hW hO hWO hOU.1
  have h5 : insideCompactly (around O z) (around U z) := inside_around_of hOU
  have hOU' : O ≤ U := subset_closure.trans hOU.2
  have h4 : insideCompactly (around W z) (around U z) := by
    refine inside_around_of ⟨hWO.1, hWO.2.trans (subset_closure.trans hOU.2)⟩
  have h6 := N25_1Fin.law_stop E hs' ⟨hP.1, hP.2.1, h4⟩
  have h7 := ae_exit_local hk hG hV hP h5
  rw [← h6.2] at h7
  filter_upwards [N25_1Fin.rg_proper E hs', ae_of_ae_map h6.1 h7] with x a1 a2
  refine ⟨a1, ?_⟩
  rw [← move_restrict around_maps around_maps (subset_closure.trans h5.2) hOU']
  exact a2

/-- **The transfer for a window.** `T` is the exit time of the plane ray from `W`. Up to `T` the ray in the domain is alive
and is at the same point at the same time. One plane field `g` serves all seeds in `W`. -/
theorem windowTransfer :
  ∀ {k : ℝ}, flowing k → PlaneGraph (sd k) → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
    ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (P : Measure Ω) (b : Background) (θ : ℝ) (z : ι → ℂ)
      (h : Ω → Fld b.U) (γ : Ω → ι → Ray), SameField b k P z (fun _ => θ) h γ →
    ∀ W : Window, IsConnected (points W) → insideCompactly W b.U →
    ∀ Q : Set PlaneField, (∀ᵐ g ∂plaw (sd k), g ∈ Q) →
      ∀ᵐ x ∂P, ∃ g ∈ Q, ∀ i, z i ∈ points W →
        ∃ T : ℝ, ln F θ (z i) g T ∉ points W ∧ (∀ s < T, ln F θ (z i) g s ∈ points W) ∧
          ∀ s ≤ T, Ray.live (around b.U (z i)) (γ x i) s ∧ Ray.atPoint b.U (z i) (γ x i) s = ln F θ (z i) g s := by
  intro k hk hG F hF Ω ι _ _ P b θ z h γ hs W hW hWU Q hQ
  obtain ⟨-, hb, -, hh, hs⟩ := hs
  have hr := N21_2.seed_r_pos (good hk)
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨-, rfl⟩
  · obtain ⟨O, hO, hWO, hOU⟩ := exists_window_between hW (show insideCompactly W U from hWU)
    have hne : (points O).Nonempty := hO.nonempty
    have hOU' : O ≤ U := subset_closure.trans hOU.2
    let G : Gauge := .turns (sd k).r
    have hGp : G.plane := hr
    have hpin : Measurable (G.pin : Fld O → Fld O) := N25_2Pin.measurable_pin hne hGp
    have hLp : Measurable (G.localize O : PlaneField → Fld O) :=
      hpin.comp (N2_3R.measurable_restrictField le_top)
    have hLu : Measurable (G.localize O : Fld U → Fld O) :=
      hpin.comp (N2_3R.measurable_restrictField hOU')
    -- the good plane fields
    have hQ' : ∀ᵐ g ∂plaw (sd k), g ∈ {g | g ∈ Q ∧ ∀ i, z i ∈ points W →
        Nice (ray F θ (z i) g) ∧ lg hk hG (around W (z i)) (around O (z i))
          (reduceField (sd k).r (moveField (around O (z i)) (z i) (θ * (sd k).σ)
            (restrictField O g))) = (ray F θ (z i) g).exitPath (around W (z i))} := by
      refine hQ.and (ae_all_iff.2 fun i => ?_)
      by_cases hi : z i ∈ points W
      · filter_upwards [ae_ray hk hF θ (z i),
          ae_plane_window hk hG hF θ (windows_around hi hW hO hWO hOU.1)] with g a1 a2 _
        exact ⟨a1, a2⟩
      · exact ae_of_all _ fun _ hi' => absurd hi' hi
    have := isProb_plaw (good hk)
    have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
    have i2 : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
    have h4 := exists_loc_lift hLp hQ'
    have h5 : (gffLaw U m).map (G.localize O) ≪ (plaw (sd k)).map (G.localize O) := by
      have h6 := (N25_2.clause_one hGp h1 h2 hOU).1
      have h7 : (plaw (sd k)).map (G.localize O) = G.planeLaw O := by
        unfold plaw
        rw [N28_3.plane_background_law (good hk), Measure.map_map hLp (N21_2.measurable_rep hr)]
        rfl
      rw [h7]; exact h6
    have hh' : P.map h = gffLaw U m := hh.2.trans (ite_eq_right hU)
    have h8 := h5.ae_le h4
    rw [← hh'] at h8
    have h9 := ae_of_ae_map hh.1 (ae_of_ae_map hLu.aemeasurable h8)
    have h10 : ∀ᵐ x ∂P, ∀ i, z i ∈ points W → _ := ae_all_iff.2 fun i => by
      by_cases hi : z i ∈ points W
      · exact (ae_proper_window hk hG hU h1 h2 h3 θ (hs i) hi hW hO hWO hOU).mono fun _ a _ => a
      · exact ae_of_all _ fun _ hi' => absurd hi' hi
    filter_upwards [h9, h10] with x ⟨g, ⟨hg, hg1⟩, hg2⟩ hx
    refine ⟨g, hg, fun i hi => ?_⟩
    obtain ⟨a1, a2⟩ := hg1 i hi
    obtain ⟨a3, a4⟩ := hx i hi
    have a5 : G.pin (restrictField O g) = G.pin (restrictField O (h x)) := hg2
    have hOc : ∀ w ∈ points (around O (z i)), w + z i ∈ points O := around_maps
    have a6 : (Ray.stop (around U (z i)) (around W (z i)) (γ x i)).exitPath (around W (z i)) =
        (ray F θ (z i) g).exitPath (around W (z i)) := by
      have a4U : lg hk hG (around W (z i)) (around O (z i)) (reduceField (sd k).r
            (moveField (around O (z i)) (z i) (θ * (sd k).σ) (restrictField O (h x)))) =
          (Ray.stop (around U (z i)) (around W (z i)) (γ x i)).exitPath (around W (z i)) := a4
      rw [← a4U, ← a2, ← reduce_pin hne hr hOc, ← a5, reduce_pin hne hr hOc]
    have h0 : (0 : ℂ) ∈ points (around W (z i)) := mem_around.2 (by rwa [zero_add])
    have hWU' : insideCompactly (around W (z i)) (around U (z i)) := inside_around_of hWU
    obtain ⟨c1, c2⟩ := leaves_window a1 hi hWU.1
    exact ⟨(ray F θ (z i) g).exitTime (around W (z i)), c1, c2, follows_of_match a3 a1 h0 hWU' a6⟩
  · have hh' : P.map h = plaw (sd k) := hh.2
    have h1 : ∀ᵐ x ∂P, ∀ i, ∃ j : ℤ, γ x i = ((ray F θ (z i) (h x)).addIndex j).sequence :=
      ae_all_iff.2 fun i => sample_ray hk hF hh (hs i)
    have h2 : ∀ᵐ g ∂plaw (sd k), ∀ i, Nice (ray F θ (z i) g) := ae_all_iff.2 fun i => ae_ray hk hF θ (z i)
    rw [← hh'] at h2 hQ
    filter_upwards [h1, ae_of_ae_map hh.1 h2, ae_of_ae_map hh.1 hQ] with x a1 a2 a3
    refine ⟨h x, a3, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := a1 i
    rw [hj]
    obtain ⟨c1, c2⟩ := leaves_window (a2 i) hi hWU.1
    refine ⟨(ray F θ (z i) (h x)).exitTime (around W (z i)), c1, c2, fun s _ => ⟨?_, congrArg (· + z i) ((a2 i).posAt j (z i) s)⟩⟩
    have hl : s ∈ N25_6Fin.Alive (around (⊤ : Window) (z i)) ((ray F θ (z i) (h x)).addIndex j).sequence := by
      rw [(a2 i).alive]; trivial
    exact hl

/-- **Piece 2.** -/
theorem discTransfer : DiscTransfer := by
  intro k hk hG F hF Ω _ P b θ z h γ hs o s hs0 hin Q hQ
  have e4 : points (ballWin o (4 * s)) = ball o (4 * s) := isOpen_ball.interior_eq
  have e6 : points (ballWin o (6 * s)) = ball o (6 * s) := isOpen_ball.interior_eq
  have hW : IsConnected (points (ballWin o (4 * s))) := by
    rw [e4]; exact (convex_ball _ _).isConnected (nonempty_ball.2 (by linarith))
  have hWU : insideCompactly (ballWin o (4 * s)) b.U := by
    have hsub : closure (ball o (4 * s)) ⊆ closure (ball o (6 * s)) :=
      closure_mono (ball_subset_ball (by linarith))
    unfold insideCompactly at hin ⊢
    rw [e6] at hin
    rw [e4]
    exact ⟨hin.1.of_isClosed_subset isClosed_closure hsub, hsub.trans hin.2⟩
  filter_upwards [windowTransfer hk hG hF P b θ z h γ hs _ hW hWU Q hQ] with x ⟨g, hg, H⟩
  refine ⟨g, hg, fun i hi => ?_⟩
  obtain ⟨T, c1, c2, c3⟩ := H i (by rw [e4]; exact hi)
  rw [e4] at c1 c2
  have hX : ExitAt (Ray.atPoint b.U (z i) (γ x i)) (ball o (4 * s)) T :=
    ⟨by rw [(c3 T le_rfl).2]; exact c1, fun r hr => by rw [(c3 r hr.le).2]; exact c2 r hr⟩
  exact ⟨⟨T, T, hX, ⟨c1, c2⟩, OrderIso.refl _, fun r => (c3 r.1 r.2).2.symm⟩, T, hX, (c3 T le_rfl).1⟩

end IGBlueprint.Lib.RingStrands
