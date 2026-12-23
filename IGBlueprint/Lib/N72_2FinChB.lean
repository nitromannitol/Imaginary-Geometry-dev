import IGBlueprint.Lib.N72_2FinChA

/-!
# Node 72.2, `ChordStep`: the pieces of the walks

`pieceStep`: the interior pieces of the walks at the tip are pieces of the rays of the original field (`N47_2FinPieRay`, `N47_2FinPie`),
for legal words at the target `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin.Ch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N43_1Fin (Basis ratW RatIx ChartOk)

variable {K : ℝ} {w : Word} {d : Candidate}

/-- **The lists for the slit.** -/
theorem exists_lists (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w) {z : ℕ → ℂ} (hz : denseList hWin z) (θ : ℝ) :
    ∃ (ι : Type) (_ : Countable ι) (q : ℕ → ℂ) (v : ι → Window × Window), denseList hWin q ∧ Basis (points hWin) v ∧
      ∀ᵐ g ∂w.field K, ∀ p : Ix q v, (cds (dual K) θ q v (slitField d K g) p).trace ⊆ half ∧ ∃ j : ℕ × ℕ,
        ((cds (dual K) θ q v (slitField d K g) p).map (translate ((root d : ℝ) : ℂ))).Prefix
          (Ray.geometry hWin (z j.1) (halfRay (dual K) θ (w.outerSteps K) (z j.1) (centeredOut (dual K) g)) j.2) := by
  have hk := dual_flowing hK
  set f := translate ((root d : ℝ) : ℂ) with hf
  have hc : N42_1Fin.Conf (localCoord f) := N42_1Fin.conf_shift (root d)
  have hl : Lift H (localCoord f) fun _ => 0 := lift_add _
  obtain ⟨hV', C⟩ := N43_1Fin.conf_of N43_1Fin.half_sc hc.hol hc.inj hl.1 hl.2
  set V := N43_1Fin.imW (localCoord f) hWin with hVd
  have hV : V ≤ hWin := by
    show points V ⊆ points hWin
    rw [hV']; rintro _ ⟨z, hz, rfl⟩; exact hc.maps hz
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hz hV hne
  have hw' := N43_1Fin.ratW_basis (points hWin)
  refine ⟨_, inferInstance, _, _, C.pull_dense hz hV hen, C.pull_basis hw' hV, ?_⟩
  have hbv : ((d.profile K w).moved d.x).valid := moved_valid (profile_valid d K w) _
  have f1 := N43_1Fin.ae_chart hk (N47_2Fin.Pie.planeVersion hk) C hHG hHt hHc le_rfl (N25_6Fin.mean_spec hbv).1 θ hw' hV (q := z) (e := en)
  have f2 := slit_ae hK hw hd f1
  have f3 := rays_known hk (outerSteps_valid K w) hz θ
  obtain ⟨o1, o2⟩ := out_law K w
  rw [← o2] at f3
  filter_upwards [f2, ae_of_ae_map o1 f3] with g g1 g2 p
  have hs := slit_move (by linarith : 0 < K) hd.1 hd.2.1 g
  have hch : ChartOk (dual K) (θ * (Seed.flow (dual K) 0 0).σ) hWin V (localCoord f) _ z en (ratW (points hWin)) (slitField d K g)
      (centeredOut (dual K) g) :=
    g1 hWin (centeredOut (dual K) g) hV fun O' _ hO' => by
      have hO'' : O' ≤ hWin := subset_closure.trans hO'
      rw [hs, ← N27_3Fin.pullAdd_self hO'']
      have q4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O') (f := localCoord f)
        (g := fun v => v) (a := fun _ => 0) (b := fun _ => 0) C.fd C.bij.injOn
        (fun v hv => hV (C.bij.mapsTo hv)) continuousOn_const differentiableOn_id (injOn_id _)
        (fun v hv => hO'' hv) continuousOn_const (centeredOut (dual K) g)
      exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => by simp) _)
  obtain ⟨h1, p', h2⟩ := cds_chart (fun _ _ => rfl) C hw' hV hen hch p
  obtain ⟨m, hm⟩ := g2.1 p'
  exact ⟨h1, (p'.1.1, m), h2 ▸ hm⟩

/-- **The interior pieces of the two walks are pieces of the rays of the original field**, which the rays have not met before. -/
def PieceFresh : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (d : Candidate), 4 < K → Leg d w → u ∈ H →
  denseList hWin z → d.valid K w → ∀ᵐ g ∂w.field K, d.available K w g →
    ∀ s : Side, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1, ((d.banks K w u g s).part p q).trace ⊆ disc →
      ∃ i n, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1,
        ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
          (roundOut u)).part r t = (d.banks K w u g s).part p q ∧
        ∀ y ∈ Ico (0 : ℝ) r,
          ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
            (roundOut u)).run y ∉ ((d.banks K w u g s).part p q).trace

/-- **The interior pieces of the walks are fresh pieces of the rays of the original field.** -/
theorem pieceFresh : PieceFresh := by
  intro K w u z d hK hw hu hz hd
  have hk := dual_flowing hK
  have hbv := moved_valid (profile_valid d K w) d.x
  have hPr := prob_law hk hbv
  have key : ∀ s : Side, ∀ᵐ g ∂w.field K, d.available K w g →
      ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1, ((d.banks K w u g s).part p q).trace ⊆ disc →
      ∃ i n, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1,
        ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
          (roundOut u)).part r t = (d.banks K w u g s).part p q ∧
        ∀ y ∈ Ico (0 : ℝ) r,
          ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
            (roundOut u)).run y ∉ ((d.banks K w u g s).part p q).trace := by
    intro s
    obtain ⟨ι, _, q, v, hq, hvB, hR⟩ := exists_lists hK hw hd hz s.θ
    obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
    have hL : ∀ᵐ ω ∂((d.profile K w).moved d.x).law,
        Lifted (dual K) (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan ω) ω := by
      have hpl := hd.2.2.1.1
      filter_upwards [ae_path hk hbv hpl (profile_permits hK hw hd (plan_angles hd))] with ω h1
      rw [result_eq hk hpl.2.2 h1]
      exact lifted_path h1 _
    have hF := ae_all_iff.2 fun m => tip_fol hk (Pie.shortHelpers hk) (N47_2Fin.Pie.planeVersion hk) (side_valid s) hI
      ((slit_permits hK hw hd).mono fun h a hl => permits_mono (a hl) (side_sub s)) hL hq hvB m
    obtain ⟨o1, o2⟩ := out_law K w
    have hG := rays_known hk (outerSteps_valid K w) hz s.θ
    rw [← o2] at hG
    filter_upwards [slit_ae hK hw hd hF, slit_ae hK hw hd (slit_path hK hw hd s), slit_ae hK hw hd (slit_state hK hw hd),
      slitStep K w d hK hw hd, hR, ae_of_ae_map o1 hG] with g g1 g2 g3 g4 g5 g6 ha p hp q' hq' hs
    have hl := live_of_available (K := K) (w := w) g3 ha
    have hS := g4 ha
    obtain ⟨m, e1, e2, e3, e4⟩ := Pie.walk_chord hk s (g2 hl)
    have hW : d.walks K w g s = (runOf (dual K) [foreverTurn s.θ s] (d.slit K w g) m).state.past :=
      congrArg (fun c : Outward => c.state.past) e1
    have hoff := hS.off s
    have hb : d.banks K w u g s = (d.walks K w g s).map (d.place u ∘ (d.slit K w g).state.chart) := rfl
    rw [hb, hW] at hs ⊢
    rw [hW] at hoff
    obtain ⟨j, r, hr, t, ht, h1, h2⟩ := pieces_disc hu hd.1 hd.2.1 hS.geo e2 e3 e4 hoff (fun p => (g5 p).1)
      (G := fun j : ℕ × ℕ => Ray.geometry hWin (z j.1) (halfRay (dual K) s.θ (w.outerSteps K) (z j.1) (centeredOut (dual K) g)) j.2)
      (fun j => g6.2 j.1 j.2) (fun p => (g5 p).2) (g1 m hl) hp.1 hq'.1 hq'.2 hs
    exact ⟨j.1, j.2, r, hr, t, ht, h1, h2⟩
  filter_upwards [key .left, key .right] with g g1 g2 ha s
  cases s
  · exact g1 ha
  · exact g2 ha

theorem pieceStep_of_fresh (h : PieceFresh) : PieceStep := by
  intro K w u z d hK hw hu hz hd
  filter_upwards [h K w u z d hK hw hu hz hd] with g hg ha s p hp q hq hs
  obtain ⟨i, n, r, hr, t, ht, h1, -⟩ := hg ha s p hp q hq hs
  exact ⟨i, n, r, hr, t, ht, h1⟩

/-- **PieceStep** of node 47.2. -/
theorem pieceStep : PieceStep := pieceStep_of_fresh pieceFresh

end IGBlueprint.Lib.N72_2Fin.Ch
