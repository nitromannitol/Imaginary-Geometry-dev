import IGBlueprint.Lib.N65_4FinT1
import IGBlueprint.Lib.N65_4FinSte
import IGBlueprint.Lib.N57_2FinLcr
import IGBlueprint.Lib.N29_11FinStop

/-!
# Node 65.4: the rays of a list in two fields which agree in an open set

`ray_twin`: two rays from one point, in fields which agree in `O`, have a common stopped trace which leaves a given compact subset of `O`. `rides_twin`: a curve which
runs along rays in one field near a time runs along rays in the other field. `start_twin`: the closed rays have a common start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (ratW ratW_basis Trk codeO)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_4Fin (trk_live)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (LocArc Fol)
open IGBlueprint.Lib.N29_11Fin (Stp)
open IGBlueprint.Lib.N64_3Fin (Good late_code)

variable {k θ : ℝ} {b : Steps} {v : ℂ} {h h' : HField} {O : Set ℂ}

theorem germ_eq {x y : ℝ → ℂ} {s : ℝ} (h : ∀ᶠ r in 𝓝 s, y r = x r) : Germ x y s s := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, half_pos hε, id, rfl, continuousOn_id, strictMonoOn_id, fun r hr => h1 ?_⟩
  show dist r s < ε
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]

theorem trn (a : ℂ) (p : Sph) : translate (-a) (translate a p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (by ring : z + a + -a = z)

/-- A ray stopped at a live time is a stopped capacity ray. -/
theorem stp_ray (hG : Good k θ b v h) {T : ℝ} (hT : T ∈ Lv k θ b v h) (x : Trk (Xr k θ b v h) v T) :
    ∃ n, Stp (halfRay k θ b v h n) T (x.crv.map (translate (-v))) ∧ ∀ t ≤ T, Xr k θ b v h t = (halfRay k θ b v h n).η t + v := by
  obtain ⟨n, hn⟩ := id hT
  have hw := hG.1.1.walks
  have he : ∀ t ≤ T, Xr k θ b v h t = (halfRay k θ b v h n).η t + v := fun t ht => by
    show N25_6Fin.posAt _ _ _ + v = _
    rw [(hw.read (ht.trans hn)).2]
  have hg := N30_1PastGeometry.geometricTo_mono (hw.geo n) hn
  have hc : x.crv = ((halfRay k θ b v h n).prefixTo T).map (translate v) := by
    have h0 : Trk (fun t => (halfRay k θ b v h n).η t + v) v T := ⟨hg.2.2.1.add continuousOn_const, by simpa using hg.1.add_const v⟩
    rw [N30_1RayPrefix.prefixTo_map_eq_raw hg v]
    show Curve.ofRaw x.raw = Curve.ofRaw h0.raw
    rw [x.raw_congr h0 fun t ht => he t ht]
  refine ⟨n, ⟨hg, fun s hs => ?_, ?_⟩, he⟩
  · obtain ⟨d, hd, h1, h2⟩ := locArc_fine hG s (show s ∈ Lv k θ b v h from ⟨n, hs.le.trans hn⟩)
    have hm : 0 < min d (T - s) := lt_min hd (by linarith)
    have hsub : Icc (s - min d (T - s)) (s + min d (T - s)) ⊆ Icc (s - d) (s + d) :=
      Icc_subset_Icc (by linarith [min_le_left d (T - s)]) (by linarith [min_le_left d (T - s)])
    have h3 : ∀ r ∈ Icc (s - min d (T - s)) (s + min d (T - s)), (halfRay k θ b v h n).η r = Xr k θ b v h r - v := fun r hr => by
      rw [he r (by linarith [hr.2, min_le_right d (T - s)])]; ring
    exact ⟨_, hm, ((h1.mono hsub).sub continuousOn_const).congr h3, fun p hp q hq e => h2 (hsub hp) (hsub hq) (by
      rw [h3 p hp, h3 q hq] at e; exact sub_left_injective e)⟩
  · rw [hc, N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) (N5_2.continuous_translate _).continuousOn (mapsTo_univ _ _)
      (N5_2.continuous_translate _).continuousOn, show translate (-v) ∘ translate v = id from funext fun p => trn _ p, N1_1.map_id]

/-- **Two rays in fields which agree in `O`** have a common stopped trace, which leaves a compact set `K`. -/
theorem ray_twin (hO : IsOpen O) (hs : Same O h h') (hG : Good k θ b v h) (hG' : Good k θ b v h') {K : Set ℂ} (hK : IsCompact K) (hc : IsConnected K)
    (hKO : K ⊆ H ∩ O) (hvK : v ∈ K) : ∃ T ∈ Lv k θ b v h, ∃ T' ∈ Lv k θ b v h', ∃ (x : Trk (Xr k θ b v h) v T) (x' : Trk (Xr k θ b v h') v T'),
      x.crv = x'.crv ∧ Xr k θ b v h T ∉ K ∧ ∀ a, insert v (Xr k θ b v h '' Iic a) ⊆ K → a < T := by
  have hoO : IsOpen (H ∩ O) := N59_2Fin.isOpen_uh.inter hO
  obtain ⟨l, l1, l2⟩ := (ratW_basis (points hWin)).ex K (H ∩ O) hK hc hoO hKO inter_subset_left
  obtain ⟨T, hT, -, hT3, x, e⟩ := hG.1.2 l (l1 hvK)
  obtain ⟨T', hT', -, hT3', x', e'⟩ := hG'.1.2 l (l1 hvK)
  have hle : (ratW (points hWin) l).2 ≤ win (H ∩ O) := fun z hz => by
    show z ∈ points (win (H ∩ O)); rw [N61_3Fin.pts hO]; exact l2 (subset_closure hz)
  have e1 : restrictField (ratW (points hWin) l).2 h = restrictField (ratW (points hWin) l).2 h' := by
    rw [← N28_2Fin.restrict_restrict hle (N61_3Fin.win_sub hO) h, ← N28_2Fin.restrict_restrict hle (N61_3Fin.win_sub hO) h',
      show restrictField (win (H ∩ O)) h = _ from hs]
  refine ⟨T, hT, T', hT', x, x', ?_, fun hn => hT3 (l1 hn), fun a ha => late_code (ha.trans l1) hT3⟩
  rw [← e1] at e'
  exact e.symm.trans e'

/-- **A curve which runs along rays in one field** does so in the other field. -/
theorem rides_twin {K : ℝ} {w : Word} {z : ℕ → ℂ} {s : Side} {g g' : HField} {X : Curve} {t : ℝ} {p : ℂ} (hz : ∀ i, z i ∈ H) (hR : RayGood K w z g)
    (hR' : RayGood K w z g') (hO : IsOpen O) (hs : Same O (centeredOut (dual K) g) (centeredOut (dual K) g')) (hX : Rides K w z s g X t)
    (hp : X.run t = pt p) (hpO : p ∈ O) : Rides K w z s g' X t := by
  obtain ⟨i, τ, hτ, gX⟩ := hX
  have e1 : Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) τ = p := by rw [gX.pos, hp]; rfl
  obtain ⟨j, hj, τ', hτ', h1, h2⟩ := hR.short i s τ hτ O (by rw [e1]; exact hO.mem_nhds hpO)
  have hG := hR.good j s
  have hG' := hR'.good j s
  obtain ⟨q, tr⟩ := hG.tr (hz j)
  obtain ⟨c1, c2, c3⟩ := tr.run hτ'
  obtain ⟨T, hT, T', hT', x, x', ex, -, hlt⟩ := ray_twin hO hs hG hG' c1 c2 (fun y hy => ⟨c3 hy, by
    rcases hy with rfl | ⟨r, hr, rfl⟩
    · exact hj
    · exact h1 r hr⟩) (mem_insert _ _)
  have hτT : τ' < T := hlt τ' subset_rfl
  obtain ⟨n, S, a1⟩ := stp_ray hG hT x
  obtain ⟨n', S', a2⟩ := stp_ray hG' hT' x'
  rw [ex] at S
  obtain ⟨ι, hι⟩ := S.iso S' (z j)
  have hιT : ((ι ⟨τ', hτT.le⟩ : Iic T') : ℝ) < T' := by
    have h3 : ι ⟨τ', hτT.le⟩ < ι ⟨T, mem_Iic.2 le_rfl⟩ := ι.strictMono hτT
    exact lt_of_lt_of_le (show ((ι ⟨τ', hτT.le⟩ : Iic T') : ℝ) < (ι ⟨T, mem_Iic.2 le_rfl⟩ : Iic T') from h3) (ι ⟨T, mem_Iic.2 le_rfl⟩).2
  refine ⟨j, _, (hG'.tr (hz j)).choose_spec.down T' hT' _ hιT.le, gX.trans (h2.trans ((germ_eq ?_).trans ((hι τ' hτT).trans (germ_eq ?_))))⟩
  · filter_upwards [Iio_mem_nhds hτT] with r hr using (a1 r (le_of_lt hr)).symm
  · filter_upwards [Iio_mem_nhds hιT] with r hr using a2 r (le_of_lt hr)

/-- **The closed rays have a common start.** -/
theorem start_twin (hk : flowing k) (hb : b.valid) (hv : v ∈ H) (hO : IsOpen O) (hvO : v ∈ O) (hs : Same O h h') (hG : Good k θ b v h) (hG' : Good k θ b v h') :
    ∃ t ∈ unitInterval, ∃ t' ∈ unitInterval, (halfPath k θ b v h).part 0 t = (halfPath k θ b v h').part 0 t' ∧
      (halfPath k θ b v h).run t ≠ (halfPath k θ b v h).run 0 := by
  obtain ⟨T, hT, T', hT', x, x', ex, h1, -⟩ := ray_twin hO hs hG hG' isCompact_singleton isConnected_singleton (singleton_subset_iff.2 ⟨hv, hvO⟩) rfl
  obtain ⟨t, ht, e1⟩ := N57_2Fin.crv_prefix hk hb hv hG hT x
  obtain ⟨t', ht', e2⟩ := N57_2Fin.crv_prefix hk hb hv hG' hT' x'
  refine ⟨t, ht, t', ht', e1.trans (ex.trans e2.symm), fun e => h1 ?_⟩
  have h2 := N43_2Fin.crv_finish x
  rw [← e1] at h2
  have h3 : ((halfPath k θ b v h).part 0 t).finish = (halfPath k θ b v h).run t := N47_3Fin.run_part_one _ _ _
  rw [h3, e, (stem_clock hG).2.1] at h2
  exact OnePoint.coe_injective h2.symm

end IGBlueprint.Lib.N65_4Fin
