import IGBlueprint.Lib.N27_5ChtField
import IGBlueprint.Lib.N27_5FinHRCut
import IGBlueprint.Lib.N27_5FinConC

/-!
# Node 27.5, the conic side: a passage read in a stopped ray

`exists_disc`: a rational disc between a compact set and a disc. `exists_window`: one of countably many windows
contains a disc and the past. `stopRead`: before the exit a passage is the stopped ray. `hits_of_rel`: the relation
`CRel` of the stopped ray at a rational time represents a fresh arc of the passage after this time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_5FinHR (rc ray_ne ray_pos fresh_ne)
open IGBlueprint.Lib.N25_1Fin (mem_around Rg.stop_absolute Rg.level Rg.level_absolute Wins)

theorem points_disc (c : ℂ) (ρ : ℝ) : points (ballWin c ρ) = ball c ρ := isOpen_ball.interior_eq

/-- **A rational disc between a compact set and a disc.** -/
theorem exists_disc {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) {c : ℂ} {ρ : ℝ} (h : K ⊆ ball c ρ) :
    ∃ d : ℚ × ℚ × ℚ, K ⊆ ball (rc d) (d.2.2 : ℝ) ∧ closure (ball (rc d) (d.2.2 : ℝ)) ⊆ ball c ρ := by
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hne (f := fun y => dist y c) (by fun_prop)
  set ρ₁ := dist x c with hρ₁
  have h1 : ρ₁ < ρ := h hx
  set ε := ρ - ρ₁ with hε
  have he : 0 < ε := sub_pos.2 h1
  obtain ⟨a, ha⟩ := exists_rat_near c.re (show (0 : ℝ) < ε / 8 by positivity)
  obtain ⟨b, hb⟩ := exists_rat_near c.im (show (0 : ℝ) < ε / 8 by positivity)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ρ₁ + ε / 4 < ρ₁ + ε / 2 by linarith)
  have hd : dist c (rc (a, b, r)) < ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [rc, Complex.sub_re, Complex.sub_im]
    linarith
  refine ⟨(a, b, r), fun y hy => mem_ball.2 ?_, closure_ball_subset_closedBall.trans fun y hy => mem_ball.2 ?_⟩
  · have h2 : dist y c ≤ ρ₁ := hm hy
    calc dist y (rc (a, b, r)) ≤ dist y c + dist c (rc (a, b, r)) := dist_triangle _ _ _
      _ < r := by linarith
  · have h2 : dist y (rc (a, b, r)) ≤ r := hy
    calc dist y c ≤ dist y (rc (a, b, r)) + dist c (rc (a, b, r)) := dist_triangle_right _ _ _
      _ < ρ := by linarith

variable {U : Window} {z : ℂ} {g : Ray} {p : Seed} {θ T : ℝ} {m : ℤ} {n : ℕ}

theorem closure_shift (z : ℂ) (c : ℂ) (ρ : ℝ) {x : ℂ} (hx : x ∈ closure (ball (c - z) ρ)) :
    x + z ∈ closure (ball c ρ) := by
  have h1 : ball (c - z) ρ = Homeomorph.addRight z ⁻¹' ball c ρ := by
    ext y
    show _ ↔ y + z ∈ ball c ρ
    rw [mem_ball_iff_norm, mem_ball_iff_norm, show y + z - c = y - (c - z) by ring]
  rw [h1, ← Homeomorph.preimage_closure] at hx
  exact hx

/-- **A window for a disc at a visited point and the past.** -/
theorem exists_window (hF : Fine (around U z) g) (hg : N25_1Fin.Rg p (around U z) g) {W : ℕ → Window}
    (hW : Wins U z W) (hT : T ≤ Ray.endTime (around U z) g n) {c : ℂ} {ρ : ℝ}
    (hc : closure (ball c ρ) ⊆ points U) {t : ℝ} (ht : t ≤ T) (hmem : (g n).η t ∈ ball (c - z) ρ) :
    ∃ k, closure (ball (c - z) ρ) ⊆ points (W k) ∧ T < (Ray.stop (around U z) (W k) g).exitTime (W k) := by
  have hin : ∀ k, insideCompactly (W k) (around U z) := fun k =>
    ⟨hW.cpt k, fun w hw => mem_around.2 (hW.sub k w hw)⟩
  have hz : z ∈ points U := by
    have := hW.sub 0 0 (subset_closure (hW.zero 0)); rwa [zero_add] at this
  have hadm := hg.adm n
  have hKc : IsConnected (closure (ball (c - z) ρ)) := ((convex_ball _ _).isConnected ⟨_, hmem⟩).closure
  have hK : IsConnected (closure (ball (c - z) ρ) ∪ (g n).trace T) :=
    hKc.union ⟨(g n).η t, subset_closure hmem, mem_insert_of_mem _ ⟨t, mem_Iic.2 ht, rfl⟩⟩
      (N22_1Fin.trace_isConnected hadm.tendsto hadm.continuous_η.continuousOn)
  obtain ⟨k, hk⟩ := hW.cover _ (isBounded_ball.isCompact_closure.union
    (N25_1Fin.isCompact_trace' hadm.continuous_η hadm.tendsto T)) hK (Or.inr (mem_insert _ _)) (by
      rintro x (hx | rfl | ⟨u, hu, rfl⟩)
      · exact hc (closure_shift z c ρ hx)
      · rwa [zero_add]
      · exact mem_around.1 (hF.walks.inside n u (le_trans hu hT)))
  exact ⟨k, subset_union_left.trans hk, hg.lt_of_trace_sub (hW.zero k) (hin k) hT (subset_union_right.trans hk)⟩

/-- **Before the exit a passage is the stopped ray.** -/
theorem stopRead (hF : Fine (around U z) g) (hg : N25_1Fin.Rg p (around U z) g) {V : Window}
    (h0 : (0 : ℂ) ∈ points V) (hW : insideCompactly V (around U z)) (hT : T ≤ Ray.endTime (around U z) g n)
    (hTV : T < (Ray.stop (around U z) V g).exitTime V) {t : ℝ} (ht : t ≤ T) :
    (Passage.fromRay U z g p θ m).pos t = (Ray.stop (around U z) V g).η t + z ∧
      Ray.logPath (around U z) g t = (Ray.stop (around U z) V g).tipLog t := by
  set e := Ray.stop (around U z) V g with he
  obtain ⟨n', hn1, hn2, -, -⟩ := hg.level h0 hW n
  have hab : e.absolute T = (g n).absolute T :=
    (Rg.stop_absolute h0 hW hg hTV.le hn2).trans (hg.level_absolute hn1 hT).symm
  constructor
  · have h1 : e.η t = (g n).η t := by
      have := congrFun (congrArg PlaneRay.η hab) t
      simpa [PlaneRay.absolute, min_eq_right ht] using this
    rw [h1]; exact ray_pos hF hT ht
  · rw [(hF.walks.read (ht.trans hT)).1, ← N29_1.tipLog_absolute (e := e) ht, hab, N29_1.tipLog_absolute ht]

/-- **The relation of the stopped ray represents the later fresh arc.** The arc on `[s, v]` is fresh and lies in
the disc of the relation. -/
theorem hits_of_rel {ι : Type} {k : ℝ} {q : ℕ → ℂ} {w : ι → Window × Window} {b : Background} {O O₁ V : Window}
    {l : Sheet} {h : Fld b.U} {c : ℂ} {ρ : ℝ} {φ : ℝ} {s r v : ℚ} (hF : Fine (around b.U l.z) g)
    (hg : N25_1Fin.Rg p (around b.U l.z) g) (hO : O ≤ b.U) (hl : l.over O) (hO₁ : O₁ ≤ b.U)
    (hB : ballWin c ρ ≤ O) (hB₁ : ballWin c ρ ≤ O₁) (h0 : (0 : ℂ) ∈ points V)
    (hW : insideCompactly V (around b.U l.z)) (hn : (v : ℝ) ≤ Ray.endTime (around b.U l.z) g n)
    (hv : (v : ℝ) < (Ray.stop (around b.U l.z) V g).exitTime V) (hφ : -θ * p.σ - m * p.r = -φ * chi k)
    (hR : CRel k p V l m q w s c ρ (N27_3K8.seen b p l.z θ O₁ h) (Ray.stop (around b.U l.z) V g))
    (hsr : (s : ℝ) < r) (hrv : (r : ℝ) < v) (hfr : ∀ y ∈ Icc (s : ℝ) v, (Passage.fromRay b.U l.z g p θ m).fresh y)
    (hin : ∀ y ∈ Icc (s : ℝ) v, (Passage.fromRay b.U l.z g p θ m).pos y ∈ ball c ρ) (hmk : l.marked b.U g s m)
    {O' D : Set ℂ} (hO' : IsOpen O') (hD : IsOpen D) (hr : (Passage.fromRay b.U l.z g p θ m).pos r ∈ O')
    (hA : (Passage.fromRay b.U l.z g p θ m).pos '' Icc (r : ℝ) v ⊆ D) :
    HitsK (.flow k 0 0) (φ * (Seed.flow k 0 0).σ) q w (l.field O p h) O' D
      (arc (Passage.fromRay b.U l.z g p θ m).pos r v) := by
  set a := Passage.fromRay b.U l.z g p θ m with ha
  set e := Ray.stop (around b.U l.z) V g with he
  have hsv : (s : ℝ) < v := hsr.trans hrv
  have hpos : ∀ t ≤ (v : ℝ), a.pos t = e.η t + l.z := fun t ht => (stopRead hF hg h0 hW hn hv ht).1
  have hball : ∀ t ≤ (v : ℝ), a.pos t ∈ ball c ρ → e.η t ∈ ball (c - l.z) ρ := fun t ht h1 => by
    rw [hpos t ht, mem_ball_iff_norm] at h1
    rw [mem_ball_iff_norm, show e.η t - (c - l.z) = e.η t + l.z - c by ring]; exact h1
  have hI : ∀ t ≤ (v : ℝ), t ∈ a.I := fun t ht => ⟨n, ht.trans hn⟩
  have hs : (s : ℝ) ∈ Icc (s : ℝ) v := ⟨le_rfl, hsv.le⟩
  have H := hR (hsv.le.trans hv.le) (fun u hu h1 => ?_) (hball s hsv.le (hin s hs)) ?_ r v hsr hrv hv.le
    (fun y hy => ⟨hball y hy.2 (hin y ⟨hy.1.le, hy.2⟩), ?_⟩) O' (D ∩ ball c ρ) hO' (hD.inter isOpen_ball)
    (by rw [← hpos r hrv.le]; exact hr) (fun y hy => ?_) inter_subset_right
  · have h1 : arc a.pos r v = arc (fun y => e.η y + l.z) r v :=
      N43_1Fin.arc_congr hrv.le fun y hy => hpos y hy.2
    rw [h1]
    refine (hitsK_sheet hO hl hO₁ hB hB₁ ?_
      (show D ∩ ball c ρ ⊆ points (ballWin c ρ) by rw [points_disc]; exact inter_subset_right) H).mono subset_rfl inter_subset_left
    show θ * p.σ + m * p.r = φ * chi k
    linarith
  · refine fresh_ne (hfr s hs) (hI u (hu.le.trans hsv.le)) hu ?_
    rw [hpos u (hu.le.trans hsv.le), hpos s hsv.le, h1]
  · have h1 : l.log (Ray.atPoint b.U l.z g s) = deck m (Ray.logPath (around b.U l.z) g s) := hmk
    rw [hF.atPoint_eq (p := p) (θ := θ) (j := m) (hI s hsv.le), ← ha, hpos s hsv.le,
      (stopRead (θ := θ) (m := m) hF hg h0 hW hn hv hsv.le).2] at h1
    exact h1
  · rintro (h1 | ⟨u, hu, h1⟩)
    · refine ray_ne (U := b.U) (z := l.z) (g := g) (p := p) (θ := θ) (m := m) (t := y) ?_
      rw [← ha, hpos y hy.2, h1, zero_add]
    · have hus : u ≤ (s : ℝ) := hu
      refine fresh_ne (hfr y ⟨hy.1.le, hy.2⟩) (hI u (hus.trans hsv.le)) (hus.trans_lt hy.1) ?_
      rw [hpos u (hus.trans hsv.le), hpos y hy.2, h1]
  · rw [← hpos y hy.2]
    exact ⟨hA ⟨y, hy, rfl⟩, hin y ⟨hsr.le.trans hy.1, hy.2⟩⟩

end IGBlueprint.Lib.N27_5Fin
