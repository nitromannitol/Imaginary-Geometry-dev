import IGBlueprint.Lib.N27_6FinWal
import IGBlueprint.Lib.N27_1FinRegion

/-!
# Node 27.6: observation regions along the corridor

`Rn n r` is a union of two truncated cones over `[-r, r]` and `[1 - r, 1 + r]` of opening and height `n + 2`. The regions with
`n` large cover any path in the half-plane from `0` to `1` (`cover_Rn`). `Obs` collects what is used of an observation region;
`Obs.region_map` parametrizes it by the half-plane, `CorW.fitsR` gives the hypotheses of the corridor comparison.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall

structure Obs (Ω : Set ℂ) (r : ℝ) : Prop where
  op : IsOpen Ω
  conn : IsConnected Ω
  simp : IsSimplyConnected Ω
  sub : Ω ⊆ H
  bdd : Bornology.IsBounded Ω
  d0 : H ∩ ball ((0 : ℝ) : ℂ) (min r 1) ⊆ Ω
  d1 : H ∩ ball ((1 : ℝ) : ℂ) (min r 1) ⊆ Ω
  real : ∀ x : ℝ, (x : ℂ) ∈ closure Ω → |x| ≤ r ∨ |x - 1| ≤ r

/-- A truncated cone over `[c - r, c + r]`. -/
def coneN (n : ℕ) (c r : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < n + 2 ∧ |z.re - c| < r + (n + 2) * z.im}

def Rn (n : ℕ) (r : ℝ) : Set ℂ := coneN n 0 r ∪ coneN n 1 r

theorem isOpen_coneN (n : ℕ) (c r : ℝ) : IsOpen (coneN n c r) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | z.im < (n : ℝ) + 2} := isOpen_lt Complex.continuous_im continuous_const
  have h3 : IsOpen {z : ℂ | |z.re - c| < r + ((n : ℝ) + 2) * z.im} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem convex_coneN (n : ℕ) (c r : ℝ) : Convex ℝ (coneN n c r) := by
  have h1 : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  have h2 : Convex ℝ {z : ℂ | z.im < (n : ℝ) + 2} := convex_halfSpace_im_lt _
  have h3 : Convex ℝ {z : ℂ | |z.re - c| < r + ((n : ℝ) + 2) * z.im} := by
    intro x hx y hy a b ha hb hab
    have e1 : (a • x + b • y).im = a * x.im + b * y.im := by simp
    have e2 : (a • x + b • y).re = a * x.re + b * y.re := by simp
    show |(a • x + b • y).re - c| < r + ((n : ℝ) + 2) * (a • x + b • y).im
    have hx3 := abs_lt.1 (show |x.re - c| < r + ((n : ℝ) + 2) * x.im from hx)
    have hy3 := abs_lt.1 (show |y.re - c| < r + ((n : ℝ) + 2) * y.im from hy)
    have hb' : b = 1 - a := by linarith
    rw [e1, e2, abs_lt, hb']
    rw [hb'] at hb
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0]; constructor <;> linarith [hy3.1, hy3.2]
    · have p1 := mul_pos h0 (sub_pos.2 hx3.1)
      have p2 := mul_pos h0 (sub_pos.2 hx3.2)
      have p3 := mul_nonneg hb (sub_pos.2 hy3.1).le
      have p4 := mul_nonneg hb (sub_pos.2 hy3.2).le
      constructor <;> nlinarith
  exact h1.inter (h2.inter h3)

theorem half_coneN (n : ℕ) (c r : ℝ) : H ∩ ball (c : ℂ) (min r 1) ⊆ coneN n c r := by
  rintro z ⟨h1, h2⟩
  have h3 : 0 < z.im := h1
  have h4 : ‖z - c‖ < min r 1 := by rwa [mem_ball, dist_eq_norm] at h2
  have h5 : |z.re - c| ≤ ‖z - c‖ := by simpa using Complex.abs_re_le_norm (z - c)
  have h6 : z.im ≤ ‖z - c‖ := by
    have := (le_abs_self _).trans (Complex.abs_im_le_norm (z - c))
    simpa using this
  have h7 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨h3, by linarith [min_le_right r 1], ?_⟩
  have := min_le_left r 1
  nlinarith [mul_nonneg h7 h3.le]

theorem obs_Rn (n : ℕ) {r : ℝ} (hr : 0 < r) : Obs (Rn n r) r := by
  have h7 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : ∀ c : ℝ, |1 / 2 - c| < 1 → (((1 / 2 : ℝ) : ℂ) + Complex.I) ∈ coneN n c r := fun c hc => by
    have e1 : (((1 / 2 : ℝ) : ℂ) + Complex.I).im = 1 := by simp
    have e2 : (((1 / 2 : ℝ) : ℂ) + Complex.I).re = 1 / 2 := by simp
    refine ⟨by rw [e1]; norm_num, by rw [e1]; linarith, ?_⟩
    rw [e1, e2]; linarith
  have h0 := hc 0 (by rw [abs_lt]; norm_num)
  have h1 := hc 1 (by rw [abs_lt]; norm_num)
  have hst : StarConvex ℝ (((1 / 2 : ℝ) : ℂ) + Complex.I) (Rn n r) := by
    rintro y (hy | hy) a b ha hb hab
    · exact Or.inl ((convex_coneN _ _ _) h0 hy ha hb hab)
    · exact Or.inr ((convex_coneN _ _ _) h1 hy ha hb hab)
  refine ⟨(isOpen_coneN _ _ _).union (isOpen_coneN _ _ _), (hst.isPathConnected (Or.inl h0)).isConnected, ?_,
    by rintro z (h | h) <;> exact h.1, ?_, (half_coneN n 0 r).trans subset_union_left,
    (half_coneN n 1 r).trans subset_union_right, fun x hx => ?_⟩
  · have hc := hst.contractibleSpace ⟨_, Or.inl h0⟩
    exact (inferInstance : SimplyConnectedSpace (Rn n r))
  · refine (isBounded_iff_forall_norm_le).2 ⟨(r + ((n : ℝ) + 2) * (n + 2) + 1) + (n + 2), ?_⟩
    have key : ∀ z : ℂ, 0 < z.im → z.im < n + 2 → |z.re| ≤ r + ((n : ℝ) + 2) * z.im + 1 →
        ‖z‖ ≤ (r + ((n : ℝ) + 2) * (n + 2) + 1) + (n + 2) := fun z h1 h2 h3 => by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_pos h1]
      nlinarith
    rintro z (h | h)
    · exact key z h.1 h.2.1 (by have := h.2.2; rw [sub_zero] at this; linarith)
    · refine key z h.1 h.2.1 ?_
      have h1 : |z.re| ≤ |z.re - 1| + |(1 : ℝ)| := by simpa using abs_add_le (z.re - 1) 1
      rw [abs_one] at h1
      linarith [h.2.2]
  · have key : ∀ c : ℝ, IsClosed {z : ℂ | |z.re - c| ≤ r + ((n : ℝ) + 2) * z.im} := fun c =>
      isClosed_le (by fun_prop) (by fun_prop)
    rw [Rn, closure_union] at hx
    rcases hx with hx | hx
    · left
      have h1 : |(x : ℂ).re - 0| ≤ r + ((n : ℝ) + 2) * (x : ℂ).im :=
        closure_minimal (fun z (hz : z ∈ coneN n 0 r) => (hz.2.2.le : |z.re - 0| ≤ r + ((n : ℝ) + 2) * z.im)) (key 0) hx
      simpa using h1
    · right
      have h1 : |(x : ℂ).re - 1| ≤ r + ((n : ℝ) + 2) * (x : ℂ).im :=
        closure_minimal (fun z (hz : z ∈ coneN n 1 r) => (hz.2.2.le : |z.re - 1| ≤ r + ((n : ℝ) + 2) * z.im)) (key 1) hx
      simpa using h1

/-- **A path from `0` to a point near `1` in the half-plane is in one of the regions.** -/
theorem cover_Rn {u : ℝ → ℂ} {I : Set ℝ} (hI : IsOpen I) (hl : ∀ t ∈ I, Iic t ⊆ I) {s : ℝ} (hs : s ∈ I)
    (hu : ContinuousOn u (I ∩ Ici s)) (h0 : u s = 0) (hH : ∀ t ∈ I, s < t → u t ∈ H)
    {r : ℝ} (hr : 0 < r) (e1 : ∀ᶠ t in late I, u t ∈ ball ((1 : ℝ) : ℂ) (min r 1)) :
    ∃ n, ∀ t ∈ I, s < t → u t ∈ Rn n r := by
  have hm : 0 < min r 1 := lt_min hr one_pos
  obtain ⟨c, hc, h2⟩ := (late_iff hI hl ⟨_, hs⟩).1 e1
  have hsm : Tendsto u (𝓝[I ∩ Ici s] s) (𝓝 0) := by
    have := (hu s ⟨hs, mem_Ici.2 le_rfl⟩).tendsto; rwa [h0] at this
  obtain ⟨η, hη, h3⟩ := Metric.tendsto_nhdsWithin_nhds.1 hsm (min r 1) hm
  have hsub : Icc (s + η) c ⊆ I ∩ Ioi s := fun t ht => ⟨hl c hc (mem_Iic.2 ht.2), mem_Ioi.2 (by linarith [ht.1])⟩
  have huc : ContinuousOn u (Icc (s + η) c) := hu.mono fun t ht => ⟨(hsub ht).1, mem_Ici.2 (mem_Ioi.1 (hsub ht).2).le⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
  obtain ⟨ε, hε, h4⟩ : ∃ ε > 0, ∀ t ∈ Icc (s + η) (c : ℝ), ε ≤ (u t).im := by
    rcases (Icc (s + η) (c : ℝ)).eq_empty_or_nonempty with h5 | h5
    · exact ⟨1, one_pos, fun t ht => by rw [h5] at ht; exact ht.elim⟩
    · obtain ⟨t₁, ht₁, h6⟩ := isCompact_Icc.exists_isMinOn h5 (Complex.continuous_im.comp_continuousOn huc)
      exact ⟨(u t₁).im, hH t₁ (hsub ht₁).1 (hsub ht₁).2, fun t ht => h6 ht⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max M (M / ε))
  refine ⟨n, fun t ht hst => ?_⟩
  by_cases h5 : t < s + η
  · refine (obs_Rn n hr).d0 ⟨hH t ht hst, ?_⟩
    have := h3 (x := t) ⟨ht, mem_Ici.2 hst.le⟩ (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hst)]; linarith)
    simpa using this
  by_cases h6 : (c : ℝ) < t
  · exact (obs_Rn n hr).d1 ⟨hH t ht hst, h2 t ht h6⟩
  have h7 : t ∈ Icc (s + η) (c : ℝ) := ⟨not_lt.1 h5, not_lt.1 h6⟩
  have h8 := hM t h7
  have h9 := h4 t h7
  have a1 := (Complex.abs_re_le_norm _).trans h8
  have a2 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h8)
  have a3 := (le_max_left _ _).trans_lt hn
  have a4 := (le_max_right _ _).trans_lt hn
  rw [div_lt_iff₀ hε] at a4
  have h10 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine Or.inl ⟨hH t ht hst, by linarith, ?_⟩
  rw [sub_zero]
  nlinarith [mul_nonneg h10 (sub_nonneg.2 h9)]

/-- The region as a flat image of the half-plane. -/
theorem Obs.region_map {Ω : Set ℂ} {r : ℝ} (h : Obs Ω r) (hr : 0 < r) : ∃ (G k₀ : ℂ → ℂ) (δ : ℝ), CapChart G δ k₀ ∧
    BijOn G H Ω ∧ MapsTo k₀ (ball 0 δ) (ball 0 r) := by
  have hm : 0 < min r 1 := lt_min hr one_pos
  have hne : Ω ≠ univ := fun h' => by
    have h1 : (0 : ℂ) ∈ Ω := by rw [h']; trivial
    have h2 : 0 < (0 : ℂ).im := h.sub h1
    simp at h2
  have chart : ∀ c : ℝ, H ∩ ball (c : ℂ) (min r 1) ⊆ Ω → BdChart Ω id c (min r 1) :=
    fun c hc => ⟨hm, differentiableOn_id, injOn_id _, fun z hz => hc hz, fun t _ ht => by
      have h2 : 0 < (id (t : ℂ)).im := h.sub ht
      simp at h2⟩
  have hd : id ((0 : ℝ) : ℂ) ≠ id ((1 : ℝ) : ℂ) := by simp
  obtain ⟨G, k₀, k₁, δ, hδ, hGd, hGb, ⟨a1, a2, a3, a4⟩, -⟩ :=
    exists_two_flat h.op h.conn h.simp hne (chart 0 h.d0) (chart 1 h.d1) hd (Or.inl rfl)
  refine ⟨G, k₀, δ, ⟨hδ, hGd, hGb.injOn, fun z hz => h.sub (hGb.mapsTo hz), a1, by simpa using a2, a4⟩, hGb,
    fun z hz => ball_subset_ball (min_le_left r 1) (by simpa using a3 hz)⟩

/-! ### The corridor over a region -/

theorem Obs.pts {Ω : Set ℂ} {r : ℝ} (h : Obs Ω r) : points (win Ω) = Ω := h.op.interior_eq

/-- The corridor. -/
def corR (K : Set ℂ) (o : Opening) (G : ℂ → ℂ) (Ω : Set ℂ) (a : ℂ → ℝ) : Corridor :=
  ⟨hWin, win Ω, 0, 1, fun u => phys K o (G u), a⟩

theorem Obs.contacts_nhds {Ω : Set ℂ} {r : ℝ} (h : Obs Ω r) (hr : 0 < r) (K : Set ℂ) (o : Opening) (G : ℂ → ℂ)
    (a : ℂ → ℝ) : (corR K o G Ω a).contacts ∈ 𝓝 (0 : ℝ) ∧ (corR K o G Ω a).contacts ∈ 𝓝 (1 : ℝ) := by
  have hm : 0 < min r 1 := lt_min hr one_pos
  have key : ∀ c : ℝ, H ∩ ball (c : ℂ) (min r 1) ⊆ Ω → (corR K o G Ω a).contacts ∈ 𝓝 c := fun c hc => by
    filter_upwards [Ioo_mem_nhds (show c - min r 1 < c by linarith) (show c < c + min r 1 by linarith)] with x hx
    show (x : ℂ) ∈ closure (points (win Ω))
    rw [h.pts]
    have hxb : (x : ℂ) ∈ ball (c : ℂ) (min r 1) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine closure_mono hc ?_
    have h1 : (x : ℂ) ∈ closure H := by
      rw [show closure (H : Set ℂ) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
      simp
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨hxb, h1⟩
  exact ⟨key 0 h.d0, key 1 h.d1⟩

variable {K : Set ℂ} {o : Opening} {W : WallCollar} {x : ℝ} {A : Set ℂ} {G k₀ Q : ℂ → ℂ} {δ : ℝ}

/-- **The corridor over a region fits.** -/
theorem CorW.fitsR (C : CorW K o W x A G k₀ Q δ) {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {U : Window}
    (hW : bankChart (points U) W.r W.f) (hadm : ZBAdmissible U) {Ω : Set ℂ} {r : ℝ} (hΩ : Obs Ω r) (hr : 0 < r)
    (hrδ : r < δ) {V : Window} (hV : points V = points U \ K) : (corR K o G Ω (aC K ℓ₁ ℓ₂ ℓ₃)).fits V := by
  have hVU : V ≤ U := by
    show points V ⊆ points U
    rw [hV]; exact sdiff_subset
  obtain ⟨u₀, hu₀⟩ := hΩ.conn.nonempty
  have hHr : IsRegion H := ⟨N27_1Fin.isOpen_H, ⟨⟨_, hΩ.sub hu₀⟩, N27_1Fin.convex_H.isPreconnected⟩⟩
  refine ⟨⟨?_, InteractingSLE.GFF.zbAdmissible_mono hVU hadm⟩, hHr, subset_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    C.tip.phys_diff, C.tip.phys_inj, ?_, C.tip.aC_lift L, fun y hy => ?_⟩
  · rw [hV]; exact ⟨_, C.maps hW (hΩ.sub hu₀)⟩
  · show IsRegion (points (win Ω))
    rw [hΩ.pts]; exact ⟨hΩ.op, hΩ.conn⟩
  · show IsCompact (closure (points (win Ω)))
    rw [hΩ.pts]; exact hΩ.bdd.isCompact_closure
  · exact inter_subset_right
  · show points (win Ω) ⊆ H
    rw [hΩ.pts]; exact hΩ.sub
  · show (0 : ℝ) ≠ 1
    norm_num
  · exact mem_interior_iff_mem_nhds.2 (hΩ.contacts_nhds hr K o G _).1
  · exact mem_interior_iff_mem_nhds.2 (hΩ.contacts_nhds hr K o G _).2
  · show MapsTo (fun u => phys K o (G u)) H (points V)
    rw [hV]; exact C.maps hW
  · refine ⟨δ - r, by linarith, inter_subset_right, fun t ht M hM hMc => ?_⟩
    rw [hV] at hM
    have hy' : (y : ℂ) ∈ closure Ω := by
      have : (y : ℂ) ∈ closure (points (win Ω)) := hy
      rwa [hΩ.pts] at this
    rcases hΩ.real y hy' with h | h
    · exact C.leaves0 ⟨by linarith [ht.1, (abs_le.1 h).1], by linarith [ht.2, (abs_le.1 h).2]⟩ hM hMc
    · exact C.leaves hW ⟨by linarith [ht.1, (abs_le.1 h).1], by linarith [ht.2, (abs_le.1 h).2]⟩
        (hM.trans sdiff_subset) hMc

end IGBlueprint.Lib.N27_6Fin
