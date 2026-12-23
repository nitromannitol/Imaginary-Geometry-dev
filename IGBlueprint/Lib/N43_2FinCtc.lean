import IGBlueprint.Lib.N43_2FinCopy
import IGBlueprint.Lib.N43_2FinRule
import IGBlueprint.Lib.N43_2FinLate

/-!
# Node 43.2: contacts of two rays of the half-plane whose angles differ by a multiple of `π`

`contactStep`: the plane rule of `N43_2FinRule`, copied level by level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N28_2Fin (Co neg)

theorem germ_of_eq {x x' : ℝ → ℂ} {s : ℝ} (h : ∀ᶠ r in 𝓝 s, x r = x' r) : Germ x x' s s := by
  obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨ε, hε, id, rfl, continuousOn_id, strictMono_id.strictMonoOn _, fun r hr => ?_⟩
  exact (h1 (by rwa [Real.closedBall_eq_Icc])).symm

/-- One side near a contact depends on the germs of the paths. -/
theorem Blocks.of_eq {β β' x x' : ℝ → ℂ} {s t : ℝ} (hβ : ∀ᶠ r in 𝓝 s, β r = β' r) (hx : ∀ᶠ r in 𝓝 t, x r = x' r)
    (h : Blocks β' x' s t) : Blocks β x s t := by
  obtain ⟨h1, h2, e, f, h3, h4⟩ := h
  have g1 := germ_of_eq hβ
  have g2 := germ_of_eq hx
  refine ⟨fun h5 => h1 ((g1.co.symm.trans h5).trans g2.co), fun h5 => h2 ((g1.co.symm.trans h5).trans g2.co_neg), e, f,
    g1.straight h3, ?_⟩
  filter_upwards [h4, hx] with u hu hu'
  have : f.height e (pass x) u = f.height e (pass x') u := by
    show -e.sign * (f.F (x u)).im = -e.sign * (f.F (x' u)).im
    rw [hu']
  rw [this]; exact hu

/-- A live time is before the exit from each high level. -/
theorem before_exit {γ : Ray} {z : ℂ} (hz : z ∈ H) (hf : N28_2Fin.Fine (around hWin z) γ) {s : ℝ}
    (hs : s ∈ N25_6Fin.Alive (around hWin z) γ) : ∃ n₀, ∀ n ≥ n₀, z ∈ points (lev n) ∧
      ∀ T, N43_1Fin.pos hWin z γ T ∉ points (lev n) → s < T := by
  have hP := path_of_fine hf
  obtain ⟨n, hn⟩ := hs
  have h1 : IsCompact ((γ n).trace s) := N25_1Fin.isCompact_trace' (hf.walks.continuous_η n) (hf.walks.geo n).1 s
  have h2 : (fun w => w + z) '' (γ n).trace s ⊆ H := by
    rintro _ ⟨w, rfl | ⟨r, hr, rfl⟩, rfl⟩
    · simpa using hz
    · have hr' : r ≤ Ray.endTime (around hWin z) γ n := le_trans hr hn
      have h3 := hP.maps (show r ∈ N25_6Fin.Alive (around hWin z) γ from ⟨n, hr'⟩)
      change N25_6Fin.posAt _ _ _ + z ∈ H at h3
      rwa [(hf.walks.read hr').2] at h3
  obtain ⟨n₀, h3⟩ := exists_lev (h1.image (continuous_id.add continuous_const)) h2
  refine ⟨n₀, fun m hm => ⟨lev_mono hm (h3 ⟨0, mem_insert _ _, zero_add z⟩), fun T hT => ?_⟩⟩
  by_contra hcon
  have hle : T ≤ s := not_lt.1 hcon
  refine hT (lev_mono hm (h3 ⟨(γ n).η T, mem_insert_of_mem _ ⟨T, hle, rfl⟩, ?_⟩))
  show (γ n).η T + z = N25_6Fin.posAt _ _ _ + z
  rw [(hf.walks.read (hle.trans hn)).2]

theorem contactStep : ContactStep := by
  intro k θ n b z w hk hb hz hw
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion (sd k) F :=
    (graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).2.1
  have h1 := copy_plane (ι := Bool) hk hF hb (fun i => if i then w else z) (fun i => if i then θ + n * π else θ)
    (fun i => by cases i <;> simpa) (plane_contact hk hF θ n z w)
  filter_upwards [h1, ae_fine_half (θ := θ) hk hb hz, ae_fine_half (θ := θ + n * π) hk hb hw] with h h2 h3 h4 s hs t ht hst
  have P1 := path_of_fine h3
  obtain ⟨n₁, hn₁⟩ := before_exit hw h4 hs
  obtain ⟨n₂, hn₂⟩ := before_exit hz h3 ht
  by_cases hB : Blocks (Xr k (θ + n * π) b w h) (Xr k θ b z h) s t
  · exact Or.inl hB
  refine Or.inr fun s' hs' hss => ?_
  obtain ⟨n₃, hn₃⟩ := before_exit hw h4 hs'
  set N := max n₁ (max n₂ n₃)
  obtain ⟨g, hg, -, h5⟩ := h2 N
  obtain ⟨w1, a1⟩ := hn₁ N (le_max_left _ _)
  obtain ⟨z1, a2⟩ := hn₂ N ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨-, a3⟩ := hn₃ N ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨T, hT, b1, b2, b3⟩ := h5 true w1
  obtain ⟨T', hT', c1, c2, c3⟩ := h5 false z1
  simp only [ite_true] at hT b1 b2 b3
  simp only [Bool.false_eq_true, ite_false] at hT' c1 c2 c3
  have d1 := a1 T b2
  have d2 := a2 T' c2
  have d3 := a3 T b2
  rcases hg s t (by rw [← b3 s d1.le, ← c3 t d2.le]; exact hst) with h6 | ⟨e, he⟩
  · exact absurd (h6.of_eq ((gt_mem_nhds d1).mono fun r hr => b3 r (le_of_lt hr))
      ((gt_mem_nhds d2).mono fun r hr => c3 r (le_of_lt hr))) hB
  · set t' := e ⟨s', hss⟩
    have hlt : (t' : ℝ) < T' := by
      by_contra hcon
      have h7 : t ≤ T' := d2.le
      have h8 : e.symm ⟨T', h7⟩ ≤ ⟨s', hss⟩ := by
        rw [← e.symm_apply_apply ⟨s', hss⟩]
        exact e.symm.monotone (not_lt.1 hcon)
      have h9 : ((e.symm ⟨T', h7⟩ : Ici s) : ℝ) ≤ s' := h8
      refine c2 ?_
      rw [c3 T' le_rfl]
      have h10 := he (e.symm ⟨T', h7⟩)
      rw [e.apply_symm_apply] at h10
      change ln F θ z g T' = _ at h10
      rw [h10, ← b3 _ (h9.trans d3.le)]
      exact b1 _ (h9.trans_lt d3)
    refine ⟨t', P1.oc.out ht hT' ⟨t'.2, hlt.le⟩, t'.2, ?_⟩
    rw [c3 _ hlt.le, b3 _ d3.le]
    exact he ⟨s', hss⟩

end IGBlueprint.Lib.N43_2Fin
