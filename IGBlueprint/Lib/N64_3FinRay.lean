import IGBlueprint.Lib.N64_3FinDefs
import IGBlueprint.Lib.N43_2FinCls

/-!
# Node 64.3, the step `AngleStep`

`crv_limit`: the curves of a ray up to its late times tend to the closed ray. `angleStep`: two rays with the same codes have the same
closed ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_4Fin (Phys trk_live trk_compact)
open IGBlueprint.Lib.N28_2Fin (around_maps moveField_apply)
open IGBlueprint.Lib.N25_6Fin (Alive tendsto_of_lands)
open IGBlueprint.Lib.CurveMeas (directedLimit_iff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k θ θ' : ℝ} {b b' : Steps} {v : ℂ} {h h' : HField}

/-- What is used of a ray which lands. -/
structure Tr (X : ℝ → ℂ) (v : ℂ) (L : Set ℝ) (q : Sph) : Prop where
  path : Path v X L
  vH : v ∈ H
  down : ∀ t ∈ L, ∀ s ≤ t, s ∈ L
  trk : ∀ t ∈ L, Trk X v t
  lim : Tendsto (fun t => pt (X t)) (late L) (𝓝 q)
  fr : q ∈ frontier half

theorem Good.tr (hv : v ∈ H) (hG : Good k θ b v h) : ∃ q, Tr (Xr k θ b v h) v (Lv k θ b v h) q := by
  obtain ⟨⟨hf, -⟩, q, hq, hl⟩ := hG
  exact ⟨q, path_of_fine hf, hv, fun t ⟨n, hn⟩ s hs => ⟨n, le_trans hs hn⟩, fun t ht => trk_live hf ht, tendsto_of_lands hl, hq⟩

/-- The run up to a time is compact, connected, and in the half-plane. -/
theorem Tr.run {X : ℝ → ℂ} {L : Set ℝ} {q : Sph} (t : Tr X v L q) {a : ℝ} (ha : a ∈ L) :
    IsCompact (insert v (X '' Iic a)) ∧ IsConnected (insert v (X '' Iic a)) ∧ insert v (X '' Iic a) ⊆ H := by
  refine ⟨(trk_compact (t.trk a ha)).1, (trk_compact (t.trk a ha)).2, insert_subset t.vH ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact t.path.maps (t.down a ha s hs)

/-- **The curves up to late times tend to the closed ray.** -/
theorem crv_limit (hv : v ∈ H) (hG : Good k θ b v h) {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ Lv k θ b v h, ∀ T ∈ Lv k θ b v h, a ≤ T →
    ∀ x : Trk (Xr k θ b v h) v T, dist x.crv (halfPath k θ b v h) < ε := by
  obtain ⟨q, t⟩ := hG.tr hv
  obtain ⟨⟨hf, -⟩, q', hq', hl'⟩ := hG
  have hC := (closeStep v _ q' hv hf hq' hl').1.1
  have hC' : Tendsto (Ray.geometry hWin v (halfRay k θ b v h)) atTop (𝓝 (halfPath k θ b v h)) := (directedLimit_iff _ _).1 hC
  obtain ⟨a, ha, h1⟩ := (mem_late t.path.ne).1 (t.lim (Metric.ball_mem_nhds q (show 0 < ε / (4 * π) by positivity)))
  obtain ⟨a', ha', haa⟩ : ∃ a' ∈ Lv k θ b v h, a < a' := by
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 t.path.op a ha
    exact ⟨a + δ / 2, h2 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), by linarith⟩
  refine ⟨a', ha', fun T hT haT x => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hT
  have hmono : StrictMono (Ray.endTime (around hWin v) (halfRay k θ b v h)) := strictMono_nat_of_lt_succ hf.walks.strict
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hC' (ε / 2) (half_pos hε)
  set n := max n₀ N
  have hTn : T ≤ Ray.endTime (around hWin v) (halfRay k θ b v h) n := hn₀.trans (hmono.monotone (le_max_left _ _))
  obtain ⟨y, hy⟩ := trk_fine hf n
  have h3 := dist_crv y hTn (ε := ε / (2 * π)) (by positivity) fun s hs => by
    have a1 : dist (pt (Xr k θ b v h s)) q < _ := h1 ⟨⟨n, hs.2⟩, haa.trans_le (haT.trans hs.1)⟩
    have a2 : dist (pt (Xr k θ b v h T)) q < _ := h1 ⟨⟨n, hTn⟩, haa.trans_le haT⟩
    refine (dist_triangle_right _ _ q).trans ((add_le_add a1.le a2.le).trans (le_of_eq ?_))
    field_simp; ring
  have h4 := hN n (le_max_right _ _)
  rw [hy] at h4
  have h5 : π / 2 * (ε / (2 * π)) = ε / 4 := by field_simp; ring
  rw [h5] at h3
  have h6 := dist_triangle x.crv y.crv (halfPath k θ b v h)
  have h3' : dist x.crv y.crv ≤ ε / 4 := h3
  linarith

/-- A stopped code after a given time. -/
theorem late_code {W : Window} {X : ℝ → ℂ} {a T : ℝ} (h1 : insert v (X '' Iic a) ⊆ points W) (h2 : X T ∉ points W) : a < T :=
  not_le.1 fun h => h2 (h1 (Or.inr ⟨T, h, rfl⟩))

/-- The codes depend on the field with its angle only. -/
theorem code_shift {W O : Window} (hO : O ≤ hWin) (v : ℂ) (c c' : ℝ) (e : shift h c = shift h' c') :
    codeO (.flow k 0 0) v c W O (restrictField O h) = codeO (.flow k 0 0) v c' W O (restrictField O h') := by
  have key : ∀ (h : HField) (c : ℝ), moveField (around O v) v c (restrictField O h) =
      restrictField (around O v) (moveField (around hWin v) v 0 (shift h c)) := fun h c => by
    rw [N43_1Fin.restrict_move hO]
    refine N25_2.fld_ext fun φ => ?_
    rw [moveField_apply around_maps, moveField_apply around_maps, zero_mul, add_zero, N25_2.restrictField_eq hO,
      N25_2.restrictField_eq hO, InteractingSLE.GFF.restrictDist_apply, InteractingSLE.GFF.restrictDist_apply, N25_2Pin.shift_apply]
    congr 2
    refine (N28_2Fin.mass_bk around_maps φ).symm.trans ?_
    unfold mass
    rw [InteractingSLE.GFF.coe_testIncl hO]
  unfold codeO
  rw [key h c, key h' c', e]

/-- **A ray is determined by the field with its angle.** -/
theorem angleStep : AngleStep := by
  intro k θ θ' b b' v h h' hk hv hG hG' e
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨a, ha, h1⟩ := crv_limit hv hG (half_pos hε)
  obtain ⟨a', ha', h1'⟩ := crv_limit hv hG' (half_pos hε)
  obtain ⟨q, t⟩ := hG.tr hv
  obtain ⟨q', t'⟩ := hG'.tr hv
  obtain ⟨c1, c2, c3⟩ := t.run ha
  obtain ⟨d1, d2, d3⟩ := t'.run ha'
  have hw := ratW_basis (points hWin)
  obtain ⟨l, l1, l2⟩ := hw.ex (insert v (Xr k θ b v h '' Iic a) ∪ insert v (Xr k θ' b' v h' '' Iic a')) (points hWin) (c1.union d1)
    ⟨c2.1.inl, c2.2.union v (mem_insert _ _) (mem_insert _ _) d2.2⟩ hWin.isOpen (union_subset c3 d3) subset_rfl
  have hvl : v ∈ points (ratW (points hWin) l).1 := l1 (Or.inl (mem_insert _ _))
  obtain ⟨T, hT, -, hT3, x, e1⟩ := hG.1.2 l hvl
  obtain ⟨T', hT', -, hT3', x', e1'⟩ := hG'.1.2 l hvl
  have r1 := h1 T hT (late_code (subset_union_left.trans l1) hT3).le x
  have r2 := h1' T' hT' (late_code (subset_union_right.trans l1) hT3').le x'
  have e2 := code_shift (k := k) (W := (ratW (points hWin) l).1) (O := (ratW (points hWin) l).2) (subset_closure.trans l2) v _ _
    (show shift h (θ * (Seed.flow k 0 0).σ) = shift h' (θ' * (Seed.flow k 0 0).σ) from e)
  have e3 : x.crv = x'.crv := e1.symm.trans (e2.trans e1')
  replace r1 : dist x.crv _ < _ := r1
  have r1 : dist x'.crv (halfPath k θ b v h) < ε / 2 := e3 ▸ r1
  exact (dist_triangle_left (halfPath k θ b v h) (halfPath k θ' b' v h') x'.crv).trans
    ((add_le_add r1.le r2.le).trans (add_halves ε).le)

end IGBlueprint.Lib.N64_3Fin
