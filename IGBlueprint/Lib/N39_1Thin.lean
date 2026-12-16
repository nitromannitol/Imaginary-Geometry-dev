import IGBlueprint.Lib.N39_1
import IGBlueprint.Lib.WeakReflect

/-!
# Node 39.1, first conjunct: ends reached at bounded capacity form a set of dimension zero

IG.tex `lem:thinends` (17734-17766). At `x` and `r = 2^{-j}` the obstacle capacity is
`a_j(x) = cap_{O_j}(Dᶜ ∩ closure A_j)` with `A_j` of radii `r/8, 2r` and `O_j` of radii `r/16, 4r`.

* `tendsto_acap`: a budget-bounded path with a cluster point `w` on the boundary has `a_j(w) → 0`.
  The annuli `O_j` with `j` in one residue class mod `6` are disjoint, and the ring estimate
  `Lib.N39_1.ring_bound` bounds every finite sum of them by `C M`.
* `obst_cover`: if `a_j(x) ≤ δ`, a competitor of energy `< 2δ`, rescaled to unit size, has squared
  `H¹` norm `O(δ)` (Poincaré, `Lib.WeakReflect.poincare`), so the cover of `Lib.PlaneCover`
  covers the obstacle by balls of summed `b`-powers `O(δ) r^b`.
* `cov_iter`: on the set `G` where `a_i(x) ≤ δ` for all `i ≥ k`, the part of `G` near a point
  of `G` lies in the obstacles of that point, so each round of covering multiplies the `b`-cost by a
  factor `θ < 1`. This replaces the branching count of the printed proof by a self-similar one.
* `dimH_ends`: the set `ends U` of boundary points with `a_j → 0` has dimension zero.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N39_1Thin

open IGBlueprint

/-! ### Dyadic scales -/

/-- the radius `2^{-j}` -/
def rad (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

theorem rad_pos (j : ℕ) : 0 < rad j := by unfold rad; positivity

theorem rad_add (i j : ℕ) : rad (i + j) = rad i * (1 / 2 : ℝ) ^ j := by unfold rad; rw [pow_add]

theorem rad_succ (j : ℕ) : rad (j + 1) = rad j / 2 := by rw [rad_add]; ring

theorem rad_anti {i j : ℕ} (h : i ≤ j) : rad j ≤ rad i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem exists_scale {t : ℝ} (ht : 0 < t) {k : ℕ} (htk : t ≤ rad k) :
    ∃ j, k ≤ j ∧ t ≤ rad j ∧ rad j < 2 * t := by
  classical
  have hex : ∃ m, rad (k + m + 1) < t := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, lt_of_le_of_lt (rad_anti (by omega)) hm⟩
  refine ⟨k + Nat.find hex, by omega, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, add_zero]; exact htk
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      rw [not_lt] at h
      have e : k + (Nat.find hex - 1) + 1 = k + Nat.find hex := by omega
      rwa [e] at h
  · have h := Nat.find_spec hex
    rw [rad_succ] at h
    linarith

theorem mem_ann {x z : ℂ} {j : ℕ} (hz : z ≠ x) (hd : ‖z - x‖ ≤ rad j) :
    ∃ i, j ≤ i ∧ ‖z - x‖ ∈ Ioo (rad i * (1 / 8)) (rad i * 2) := by
  classical
  have hd0 : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hex : ∃ m, rad (j + m) ≤ ‖z - x‖ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hd0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, (rad_anti (by omega)).trans hm.le⟩
  have h1 : rad (j + Nat.find hex) ≤ ‖z - x‖ := Nat.find_spec hex
  have h2 : ‖z - x‖ < rad (j + Nat.find hex) * 2 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, add_zero]; linarith [rad_pos j]
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      rw [not_le] at h
      have e : j + Nat.find hex = j + (Nat.find hex - 1) + 1 := by omega
      rw [e, rad_succ]; linarith
  exact ⟨j + Nat.find hex, by omega, by linarith [rad_pos (j + Nat.find hex)], h2⟩

theorem tsum_rad {b : ℝ} (hb : 0 < b) (j : ℕ) :
    ∑' i : ℕ, ENNReal.ofReal (rad (j + i)) ^ b =
      ENNReal.ofReal (rad j) ^ b * (1 - ENNReal.ofReal (1 / 2) ^ b)⁻¹ := by
  have h : ∀ i : ℕ, ENNReal.ofReal (rad (j + i)) ^ b =
      ENNReal.ofReal (rad j) ^ b * (ENNReal.ofReal (1 / 2) ^ b) ^ i := by
    intro i
    rw [rad_add, ENNReal.ofReal_mul (rad_pos j).le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
      ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      mul_comm]
  rw [tsum_congr h, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-! ### The obstacle capacity -/

/-- the obstacle `Dᶜ ∩ closure A_j` at `x` -/
def obst (U : Window) (x : ℂ) (j : ℕ) : Set ℂ :=
  (points U)ᶜ ∩ closure (points (win {z | ‖z - x‖ ∈ Ioo (rad j * (1 / 8)) (rad j * 2)}))

/-- the obstacle capacity `a_j(x)` -/
def acap (U : Window) (x : ℂ) (j : ℕ) : ℝ :=
  capacity (win {z | ‖z - x‖ ∈ Ioo (rad j * (1 / 16)) (rad j * 4)}) (obst U x j)

theorem capacity_nonneg (U : Window) (K : Set ℂ) : 0 ≤ capacity U K :=
  Real.sInf_nonneg fun c hc => by
    obtain ⟨g, -, rfl⟩ := hc
    exact Lib.N39_1.energy_nonneg _ _

theorem notMem_of_frontier {U : Window} {w : ℂ} (hw : w ∈ frontier (points U)) :
    w ∉ points U := by
  intro h
  rw [frontier, Set.mem_sdiff] at hw
  exact hw.2 (by rw [show interior (points U) = points U from U.isOpen.interior_eq]; exact h)

/-! ### Ends have vanishing obstacle capacities -/

theorem tendsto_acap {U : Window} {z : ℂ} {a : ℝ≥0 → ℂ} (ha : Continuous a) (h0 : a 0 = z)
    (hrange : range a ⊆ points U) {M : ℝ} (hM : ∀ s, capacity U (a '' Icc 0 s) ≤ M) {w : ℂ}
    (hw : w ∈ frontier (points U)) (hcl : MapClusterPt w atTop a) :
    Tendsto (fun j => acap U w j) atTop (𝓝 0) := by
  obtain ⟨C, hC, hR⟩ := Lib.N39_1.ring_bound (a := 1 / 16) (a' := 1 / 8) (b' := 2) (b := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hwU := notMem_of_frontier hw
  have hzU : z ∈ points U := by rw [← h0]; exact hrange (mem_range_self 0)
  have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hwU (by rw [← h]; exact hzU))
  obtain ⟨j0, hj0⟩ : ∃ j0, rad j0 * 4 < ‖z - w‖ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ‖z - w‖ / 4)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, by unfold rad; linarith⟩
  have hsum : ∀ c n : ℕ, ∑ i ∈ Finset.range n, acap U w (j0 + c + 6 * i) ≤ C * M := by
    intro c n
    obtain ⟨s, hs⟩ : ∃ s, ‖a s - w‖ < rad (j0 + c + 6 * n) * (1 / 16) := by
      have hball : ball w (rad (j0 + c + 6 * n) * (1 / 16)) ∈ 𝓝 w :=
        ball_mem_nhds w (mul_pos (rad_pos _) (by norm_num))
      obtain ⟨s, hs⟩ :=
        (hcl.frequently (p := fun y => y ∈ ball w (rad (j0 + c + 6 * n) * (1 / 16))) hball).exists
      exact ⟨s, by rwa [mem_ball, dist_eq_norm] at hs⟩
    have hK : IsCompact (a '' Icc 0 s) := isCompact_Icc.image ha
    have hKU : a '' Icc 0 s ⊆ points U := (image_subset_range _ _).trans hrange
    have hcont : ContinuousOn (fun u => ‖a u - w‖) (Icc 0 s) :=
      (continuous_norm.comp (ha.sub continuous_const)).continuousOn
    have hcross : ∀ i : Fin n, 0 < rad (j0 + c + 6 * (i : ℕ)) ∧
        ∀ t ∈ Ioo (rad (j0 + c + 6 * (i : ℕ)) * (1 / 16)) (rad (j0 + c + 6 * (i : ℕ)) * 4),
          ∃ y ∈ a '' Icc 0 s, ‖y - w‖ = t := by
      intro i
      refine ⟨rad_pos _, fun t ht => ?_⟩
      have hi : (i : ℕ) < n := i.2
      have r1 : rad (j0 + c + 6 * n) ≤ rad (j0 + c + 6 * (i : ℕ)) := rad_anti (by omega)
      have r2 : rad (j0 + c + 6 * (i : ℕ)) ≤ rad j0 := rad_anti (by omega)
      have hz' : ‖a 0 - w‖ = ‖z - w‖ := by rw [h0]
      have hmem : t ∈ Icc ‖a s - w‖ ‖a 0 - w‖ := by
        constructor <;> linarith [ht.1, ht.2]
      obtain ⟨u, hu, hut⟩ := intermediate_value_Icc' zero_le hcont hmem
      exact ⟨a u, mem_image_of_mem a hu, hut⟩
    have key : ∀ i j : Fin n, i < j →
        Disjoint (points (win {y | ‖y - w‖ ∈ Ioo (rad (j0 + c + 6 * (i : ℕ)) * (1 / 16))
          (rad (j0 + c + 6 * (i : ℕ)) * 4)}))
        (points (win {y | ‖y - w‖ ∈ Ioo (rad (j0 + c + 6 * (j : ℕ)) * (1 / 16))
          (rad (j0 + c + 6 * (j : ℕ)) * 4)})) := by
      intro i j hlt
      rw [Set.disjoint_left]
      intro y hy1 hy2
      have h1 : ‖y - w‖ ∈ Ioo (rad (j0 + c + 6 * (i : ℕ)) * (1 / 16))
          (rad (j0 + c + 6 * (i : ℕ)) * 4) :=
        interior_subset (s := {y : ℂ | ‖y - w‖ ∈ Ioo (rad (j0 + c + 6 * (i : ℕ)) * (1 / 16))
          (rad (j0 + c + 6 * (i : ℕ)) * 4)}) hy1
      have h2 : ‖y - w‖ ∈ Ioo (rad (j0 + c + 6 * (j : ℕ)) * (1 / 16))
          (rad (j0 + c + 6 * (j : ℕ)) * 4) :=
        interior_subset (s := {y : ℂ | ‖y - w‖ ∈ Ioo (rad (j0 + c + 6 * (j : ℕ)) * (1 / 16))
          (rad (j0 + c + 6 * (j : ℕ)) * 4)}) hy2
      have hij : (i : ℕ) < j := hlt
      have hle : rad (j0 + c + 6 * (j : ℕ)) ≤ rad (j0 + c + 6 * (i : ℕ)) / 64 := by
        calc rad (j0 + c + 6 * (j : ℕ)) ≤ rad (j0 + c + 6 * (i : ℕ) + 6) := rad_anti (by omega)
          _ = rad (j0 + c + 6 * (i : ℕ)) / 64 := by rw [rad_add]; ring
      linarith [h1.1, h2.2]
    have hdisj : Pairwise (fun i j : Fin n =>
        Disjoint (points (win {y | ‖y - w‖ ∈ Ioo (rad (j0 + c + 6 * (i : ℕ)) * (1 / 16))
          (rad (j0 + c + 6 * (i : ℕ)) * 4)}))
        (points (win {y | ‖y - w‖ ∈ Ioo (rad (j0 + c + 6 * (j : ℕ)) * (1 / 16))
          (rad (j0 + c + 6 * (j : ℕ)) * 4)}))) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h
      · exact (key j i h).symm
    calc ∑ i ∈ Finset.range n, acap U w (j0 + c + 6 * i)
        = ∑ i : Fin n, acap U w (j0 + c + 6 * (i : ℕ)) := Finset.sum_range _
      _ ≤ C * capacity U (a '' Icc 0 s) :=
          hR U w (a '' Icc 0 s) hK hKU n (fun i => rad (j0 + c + 6 * (i : ℕ))) hcross hdisj
      _ ≤ C * M := mul_le_mul_of_nonneg_left (hM s) hC.le
  have hres : ∀ c : ℕ, Tendsto (fun i => acap U w (j0 + c + 6 * i)) atTop (𝓝 0) := fun c =>
    (summable_of_sum_range_le (fun i => capacity_nonneg _ _) (hsum c)).tendsto_atTop_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hN : ∀ c : Fin 6, ∃ N, ∀ i ≥ N, dist (acap U w (j0 + (c : ℕ) + 6 * i)) 0 < ε :=
    fun c => Metric.tendsto_atTop.1 (hres c) ε hε
  choose N hN using hN
  refine ⟨j0 + 6 * ∑ c, N c, fun j hj => ?_⟩
  have hc : (j - j0) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hle : N ⟨(j - j0) % 6, hc⟩ ≤ ∑ c, N c :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have e : j = j0 + ((⟨(j - j0) % 6, hc⟩ : Fin 6) : ℕ) + 6 * ((j - j0) / 6) := by
    show j = j0 + (j - j0) % 6 + 6 * ((j - j0) / 6)
    omega
  rw [e]
  exact hN _ _ (by omega)

/-! ### Covering an obstacle of small capacity -/

theorem obst_cover {b : ℝ} (hb : 0 < b) : ∃ κ : ℝ, 0 < κ ∧ ∀ (U : Window) (x : ℂ) (j : ℕ) (δ : ℝ),
    0 < δ → acap U x j ≤ δ → ∃ (ι : Type) (_ : Countable ι) (c : ι → ℂ) (r : ι → ℝ),
      obst U x j ⊆ ⋃ i, ball (c i) (r i) ∧ (∀ i, 0 ≤ r i) ∧
      ∑' i, ENNReal.ofReal (r i) ^ b ≤ ENNReal.ofReal (κ * δ) * ENNReal.ofReal (rad j) ^ b := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hcov⟩ := PlaneCover.plane_cover_smooth b hb
  refine ⟨C₀ * (260 * π), by positivity, ?_⟩
  intro U x j δ hδ hj
  have hρ := rad_pos j
  have hnc : Continuous fun z : ℂ => ‖z - x‖ :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  obtain ⟨O, hO⟩ : ∃ O : Set ℂ, O = {z | ‖z - x‖ ∈ Ioo (rad j * (1 / 16)) (rad j * 4)} :=
    ⟨_, rfl⟩
  have hacap : acap U x j = capacity (win O) (obst U x j) := by rw [hO]; rfl
  have hOo : IsOpen O := by rw [hO]; exact isOpen_Ioo.preimage hnc
  have hOpts : points (win O) = O := hOo.interior_eq
  have hAo : IsOpen {z : ℂ | ‖z - x‖ ∈ Ioo (rad j * (1 / 8)) (rad j * 2)} :=
    isOpen_Ioo.preimage hnc
  have hcl : closure (points (win {z : ℂ | ‖z - x‖ ∈ Ioo (rad j * (1 / 8)) (rad j * 2)})) ⊆
      {z | ‖z - x‖ ∈ Icc (rad j * (1 / 8)) (rad j * 2)} := by
    rw [show points (win {z : ℂ | ‖z - x‖ ∈ Ioo (rad j * (1 / 8)) (rad j * 2)}) =
      {z : ℂ | ‖z - x‖ ∈ Ioo (rad j * (1 / 8)) (rad j * 2)} from hAo.interior_eq]
    exact closure_minimal (fun z (hz : ‖z - x‖ ∈ Ioo _ _) =>
      (⟨hz.1.le, hz.2.le⟩ : ‖z - x‖ ∈ Icc _ _)) (isClosed_Icc.preimage hnc)
  have hK : IsCompact (obst U x j) := by
    refine (isCompact_closedBall x (rad j * 2)).of_isClosed_subset
      (U.isOpen.isClosed_compl.inter isClosed_closure) ?_
    intro z hz
    exact mem_closedBall_iff_norm.2 (hcl hz.2).2
  have hKO : obst U x j ⊆ points (win O) := by
    rw [hOpts, hO]
    intro z hz
    have h := hcl hz.2
    exact ⟨lt_of_lt_of_le (by nlinarith) h.1, lt_of_le_of_lt h.2 (by nlinarith)⟩
  have hne : {c | ∃ g, plateau (obst U x j) (win O) g 1 ∧ c = energy (points (win O)) g}.Nonempty := by
    obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open (win O).isOpen hKO
    obtain ⟨χ', -, hχ'1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := win O)
      hK.cthickening hεU
    exact ⟨_, χ', ⟨χ'.contDiff, χ'.hasCompactSupport, χ'.tsupport_subset,
      thickening ε (obst U x j), isOpen_thickening, self_subset_thickening hε _,
      fun z hz => hχ'1 (thickening_subset_cthickening ε _ hz)⟩, rfl⟩
  have hlt : capacity (win O) (obst U x j) < 2 * δ := by rw [← hacap]; linarith
  obtain ⟨_, ⟨g, hg, rfl⟩, hgE⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨hgs, -, hgO, V, -, hKV, hg1⟩ := hg
  have hgs' : ContDiff ℝ ∞ g := hgs
  -- the rescaled competitor
  have hA : ContDiff ℝ ∞ (fun w : ℂ => x + rad j • w) :=
    contDiff_const.add (contDiff_id.const_smul _)
  have hφs : ContDiff ℝ ∞ (fun w : ℂ => g (x + rad j • w)) := hgs'.comp hA
  have hφ1 : ContDiff ℝ 1 (fun w : ℂ => g (x + rad j • w)) := hφs.of_le (by simp)
  have hsupp : ∀ w, g (x + rad j • w) ≠ 0 → ‖w‖ < 4 := by
    intro w hw
    have h1 : x + rad j • w ∈ points (win O) := hgO (subset_tsupport _ hw)
    rw [hOpts, hO] at h1
    have h2 : ‖x + rad j • w - x‖ < rad j * 4 := h1.2
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at h2
    exact lt_of_mul_lt_mul_left h2 hρ.le
  have htφ : tsupport (fun w : ℂ => g (x + rad j • w)) ⊆ closedBall 0 4 :=
    closure_minimal (fun w hw => mem_closedBall_zero_iff.2 (hsupp w hw).le) isClosed_closedBall
  have hφc : HasCompactSupport (fun w : ℂ => g (x + rad j • w)) :=
    HasCompactSupport.intro (isCompact_closedBall 0 4) fun w hw => by
      by_contra hne
      exact hw (mem_closedBall_zero_iff.2 (hsupp w hne).le)
  have hD : ∀ w, fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w =
      rad j • fderiv ℝ g (x + rad j • w) := by
    intro w
    have h1 : HasFDerivAt g (fderiv ℝ g (x + rad j • w)) (x + rad j • w) :=
      (hgs'.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => x + rad j • w) (rad j • ContinuousLinearMap.id ℝ ℂ) w :=
      ((hasFDerivAt_id w).const_smul (rad j)).const_add x
    have h3 : HasFDerivAt (fun w : ℂ => g (x + rad j • w))
        ((fderiv ℝ g (x + rad j • w)).comp (rad j • ContinuousLinearMap.id ℝ ℂ)) w := h1.comp w h2
    rw [h3.fderiv]
    ext v
    simp
  -- integrability
  have hvan : ∀ w, w ∉ closedBall (0 : ℂ) 4 → fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w = 0 :=
    fun w hw => fderiv_of_notMem_tsupport ℝ fun h => hw (htφ h)
  have hDc : Continuous fun w => fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w :=
    hφs.continuous_fderiv (by simp)
  have iD : Integrable fun w => ‖fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w‖ ^ 2 :=
    (hDc.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 4) fun w hw => by
        show ‖fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w‖ ^ 2 = 0
        rw [hvan w hw, norm_zero]; ring)
  have iDI : Integrable fun w => (fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w Complex.I) ^ 2 :=
    ((hDc.clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 4) fun w hw => by
        show (fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w Complex.I) ^ 2 = 0
        rw [hvan w hw]; simp)
  have iφ : Integrable fun w => (g (x + rad j • w)) ^ 2 :=
    (hφs.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 4) fun w hw => by
        show g (x + rad j • w) ^ 2 = 0
        have h0 : g (x + rad j • w) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun w : ℂ => g (x + rad j • w))
            fun h => hw (htφ h)
        rw [h0]; ring)
  -- Poincaré at unit scale
  have hP := WeakReflect.poincare hφ1 hφc (b := 0) (L := 4) fun w hw => by
    rw [sub_zero]
    exact (Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 (htφ hw))
  have hDI : ∫ w, (fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w Complex.I) ^ 2 ≤
      ∫ w, ‖fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w‖ ^ 2 := by
    refine integral_mono iDI iD fun w => ?_
    have h := (fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w).le_opNorm Complex.I
    rw [Complex.norm_I, mul_one, Real.norm_eq_abs] at h
    show (fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w Complex.I) ^ 2 ≤
      ‖fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w‖ ^ 2
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  -- change of variables
  have hIg : ∫ w, ‖fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w‖ ^ 2 =
      ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
    have h1 := Measure.integral_comp_smul (volume : Measure ℂ)
      (fun v => ‖fderiv ℝ g (x + v)‖ ^ 2) (rad j)
    rw [Complex.finrank_real_complex, smul_eq_mul] at h1
    have h2 := integral_add_left_eq_self (μ := (volume : Measure ℂ))
      (fun z => ‖fderiv ℝ g z‖ ^ 2) x
    calc ∫ w, ‖fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w‖ ^ 2
        = ∫ w, rad j ^ 2 * ‖fderiv ℝ g (x + rad j • w)‖ ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          show ‖fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w‖ ^ 2 =
            rad j ^ 2 * ‖fderiv ℝ g (x + rad j • w)‖ ^ 2
          rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow]
      _ = rad j ^ 2 * ∫ w, ‖fderiv ℝ g (x + rad j • w)‖ ^ 2 := integral_const_mul _ _
      _ = rad j ^ 2 * (|(rad j ^ 2)⁻¹| * ∫ v, ‖fderiv ℝ g (x + v)‖ ^ 2) :=
          congrArg (fun t => rad j ^ 2 * t) h1
      _ = ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
          rw [show (∫ v, ‖fderiv ℝ g (x + v)‖ ^ 2) = ∫ z, ‖fderiv ℝ g z‖ ^ 2 from h2,
            abs_of_pos (inv_pos.2 (pow_pos hρ 2)), ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero 2 hρ.ne'), one_mul]
  -- the energy of `g`
  have hEg : ∫ z, ‖fderiv ℝ g z‖ ^ 2 < 4 * π * δ := by
    have hU : ∫ z, ‖fderiv ℝ g z‖ ^ 2 = ∫ z in points (win O), ‖fderiv ℝ g z‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hgO h)), norm_zero]
        ring).symm
    rw [Lib.N39_1.energy_eq] at hgE
    rw [hU]
    have hπ : 0 < 2 * π := by positivity
    have := (inv_mul_lt_iff₀ hπ).1 hgE
    linarith
  -- the ball cover
  set Ms := ∫ w, ((g (x + rad j • w)) ^ 2 +
    ‖fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w‖ ^ 2) with hMs
  have hMs0 : 0 ≤ Ms := integral_nonneg fun w => by positivity
  have hMsle : Ms ≤ 260 * π * δ := by
    rw [hMs, integral_add iφ iD]
    have hP' : ∫ w, (g (x + rad j • w)) ^ 2 ≤
        64 * ∫ w, ‖fderiv ℝ (fun w : ℂ => g (x + rad j • w)) w‖ ^ 2 := by
      have := hP.trans (mul_le_mul_of_nonneg_left hDI (by norm_num))
      linarith
    rw [hIg] at hP' ⊢
    linarith
  obtain ⟨S, r', hS, hr'pos, hsub, hsumm, hbound⟩ := hcov _ hφ1 hφc
  refine ⟨S, hS.to_subtype, fun y => x + rad j • (y : ℂ), fun y => rad j * r' y, ?_,
    fun y => mul_nonneg hρ.le (hr'pos y y.2).le, ?_⟩
  · show obst U x j ⊆ ⋃ y : S, ball (x + rad j • (y : ℂ)) (rad j * r' y)
    intro z hz
    have hz1 : g z = 1 := hg1 (hKV hz)
    have hw : (1 : ℝ) ≤ g (x + rad j • ((rad j)⁻¹ • (z - x))) := by
      rw [smul_inv_smul₀ hρ.ne', show x + (z - x) = z by abel, hz1]
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (@hsub ((rad j)⁻¹ • (z - x)) hw)
    refine mem_iUnion.2 ⟨⟨y, hy⟩, ?_⟩
    rw [mem_ball, dist_eq_norm] at hwy ⊢
    have e : z - (x + rad j • y) = rad j • ((rad j)⁻¹ • (z - x) - y) := by
      rw [smul_sub, smul_inv_smul₀ hρ.ne']; abel
    show ‖z - (x + rad j • y)‖ < rad j * r' y
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_lt_mul_of_pos_left hwy hρ
  · show ∑' y : S, ENNReal.ofReal (rad j * r' y) ^ b ≤
      ENNReal.ofReal (C₀ * (260 * π) * δ) * ENNReal.ofReal (rad j) ^ b
    have hterm : ∀ y : S, ENNReal.ofReal (rad j * r' y) ^ b =
        ENNReal.ofReal (rad j) ^ b * ENNReal.ofReal (r' y ^ b) := fun y => by
      rw [ENNReal.ofReal_mul hρ.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
        ENNReal.ofReal_rpow_of_nonneg (hr'pos y y.2).le hb.le]
    rw [tsum_congr hterm, ENNReal.tsum_mul_left, mul_comm (ENNReal.ofReal (C₀ * (260 * π) * δ)),
      ← ENNReal.ofReal_tsum_of_nonneg (fun y : S => Real.rpow_nonneg (hr'pos y y.2).le _) hsumm]
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hexp : Real.exp (-c₀ / Ms) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]
      exact neg_nonpos.2 (div_nonneg hc₀.le hMs0)
    calc ∑' y : S, r' y ^ b ≤ C₀ * Ms * Real.exp (-c₀ / Ms) := hbound
      _ ≤ C₀ * Ms * 1 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hC₀.le hMs0)
      _ ≤ C₀ * (260 * π) * δ := by nlinarith [hMsle, hC₀]

/-! ### Countable covers with bounded cost -/

/-- `E` has a countable cover with summed `b`-powers of diameters at most `c` -/
def Cov (b : ℝ) (E : Set ℂ) (c : ℝ≥0∞) : Prop :=
  ∃ 𝒞 : Set (Set ℂ), 𝒞.Countable ∧ E ⊆ ⋃₀ 𝒞 ∧ ∑' s : 𝒞, ediam (s : Set ℂ) ^ b ≤ c

theorem Cov.mono {b : ℝ} {E E' : Set ℂ} {c c' : ℝ≥0∞} (h : Cov b E c) (hE : E' ⊆ E)
    (hc : c ≤ c') : Cov b E' c' := by
  obtain ⟨𝒞, h1, h2, h3⟩ := h
  exact ⟨𝒞, h1, hE.trans h2, h3.trans hc⟩

theorem Cov.empty (b : ℝ) : Cov b ∅ 0 := ⟨∅, countable_empty, empty_subset _, by simp⟩

theorem Cov.single {b : ℝ} (hb : 0 < b) (x : ℂ) : Cov b {x} 0 := by
  refine ⟨{{x}}, countable_singleton _, fun z hz => mem_sUnion.2 ⟨{x}, mem_singleton _, hz⟩, ?_⟩
  rw [tsum_singleton ({x} : Set ℂ) (fun s => ediam s ^ b), ediam_singleton,
    ENNReal.zero_rpow_of_pos hb]

theorem Cov.union {b : ℝ} {E E' : Set ℂ} {c c' : ℝ≥0∞} (h : Cov b E c) (h' : Cov b E' c') :
    Cov b (E ∪ E') (c + c') := by
  obtain ⟨𝒞, h1, h2, h3⟩ := h
  obtain ⟨𝒞', h1', h2', h3'⟩ := h'
  refine ⟨𝒞 ∪ 𝒞', h1.union h1', ?_,
    (ENNReal.tsum_union_le (fun s : Set ℂ => ediam s ^ b) 𝒞 𝒞').trans (add_le_add h3 h3')⟩
  rw [sUnion_union]
  exact union_subset_union h2 h2'

theorem Cov.iUnion {b : ℝ} {ι : Type} [Countable ι] {E : ι → Set ℂ} {c : ι → ℝ≥0∞}
    (h : ∀ i, Cov b (E i) (c i)) : Cov b (⋃ i, E i) (∑' i, c i) := by
  choose 𝒞 h1 h2 h3 using h
  refine ⟨⋃ i, 𝒞 i, countable_iUnion h1, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨s, hs, hzs⟩ := mem_sUnion.1 (h2 i hi)
    exact mem_sUnion.2 ⟨s, mem_iUnion.2 ⟨i, hs⟩, hzs⟩
  · exact (ENNReal.tsum_iUnion_le_tsum (fun s : Set ℂ => ediam s ^ b) 𝒞).trans
      (ENNReal.tsum_le_tsum h3)

theorem hausdorff_zero {b : ℝ} (hb : 0 < b) {E : Set ℂ} {c : ℕ → ℝ≥0∞}
    (hc : Tendsto c atTop (𝓝 0)) (h : ∀ n, Cov b E (c n)) : μH[b] E = 0 := by
  choose 𝒞 h1 h2 h3 using h
  have : ∀ n, Countable (𝒞 n) := fun n => (h1 n).to_subtype
  have hr : Tendsto (fun n => c n ^ b⁻¹) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := b⁻¹)).tendsto 0).comp hc
    rwa [ENNReal.zero_rpow_of_pos (inv_pos.2 hb)] at this
  have hd : ∀ n, ∀ s : 𝒞 n, ediam (s : Set ℂ) ≤ c n ^ b⁻¹ := by
    intro n s
    have h := (ENNReal.le_tsum s).trans (h3 n)
    calc ediam (s : Set ℂ) = (ediam (s : Set ℂ) ^ b) ^ b⁻¹ :=
          (ENNReal.rpow_rpow_inv hb.ne' _).symm
      _ ≤ c n ^ b⁻¹ := ENNReal.rpow_le_rpow h (inv_nonneg.2 hb.le)
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun n => ↥(𝒞 n)) b E
    (fun n => c n ^ b⁻¹) hr (fun n s => (s : Set ℂ)) (Eventually.of_forall hd)
    (Eventually.of_forall fun n z hz => by
      obtain ⟨s, hs, hzs⟩ := mem_sUnion.1 (h2 n hz)
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hzs⟩)
  refine le_antisymm (hle.trans ?_) (by positivity)
  calc liminf (fun n => ∑' s : 𝒞 n, ediam (s : Set ℂ) ^ b) atTop ≤ liminf c atTop :=
        liminf_le_liminf (Eventually.of_forall h3)
    _ = 0 := hc.liminf_eq

theorem ediam_closedBall_le (x : ℂ) (t : ℝ) : ediam (closedBall x t) ≤ ENNReal.ofReal (2 * t) := by
  refine ediam_le fun y hy z hz => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [mem_closedBall] at hy hz
  linarith [dist_triangle_right y z x]

/-- One round of covering: the part of `G` near a point of `G` lies in its obstacles. -/
theorem cov_iter {b e : ℝ} (hb : 0 < b) (he : ENNReal.ofReal e ≤ ENNReal.ofReal (1 / 2) ^ b)
    {θ : ℝ≥0∞}
    (hθ : θ = ENNReal.ofReal 4 ^ b * ENNReal.ofReal e * (1 - ENNReal.ofReal (1 / 2) ^ b)⁻¹)
    {G : Set ℂ} {k : ℕ}
    (hcov : ∀ x ∈ G, ∀ i, k ≤ i → ∃ (ι : Type) (_ : Countable ι) (c : ι → ℂ) (r : ι → ℝ),
      G ∩ {z | ‖z - x‖ ∈ Ioo (rad i * (1 / 8)) (rad i * 2)} ⊆ ⋃ l, ball (c l) (r l) ∧
      (∀ l, 0 ≤ r l) ∧
      ∑' l, ENNReal.ofReal (r l) ^ b ≤ ENNReal.ofReal e * ENNReal.ofReal (rad i) ^ b)
    (n : ℕ) : ∀ x ∈ G, ∀ t : ℝ, 0 < t → t ≤ rad k →
      Cov b (G ∩ closedBall x t) (ENNReal.ofReal (2 * t) ^ b * θ ^ n) := by
  induction n with
  | zero =>
    intro x _ t _ _
    refine ⟨{closedBall x t}, countable_singleton _,
      fun z hz => mem_sUnion.2 ⟨_, mem_singleton _, hz.2⟩, ?_⟩
    rw [tsum_singleton (closedBall x t) (fun s => ediam s ^ b), pow_zero, mul_one]
    exact ENNReal.rpow_le_rpow (ediam_closedBall_le x t) hb.le
  | succ n ih =>
    intro x hx t ht htk
    obtain ⟨j0, hkj, htj, hj2⟩ := exists_scale ht htk
    have hsc : ∀ i : ℕ, Cov b (G ∩ {z | ‖z - x‖ ∈ Ioo (rad (j0 + i) * (1 / 8)) (rad (j0 + i) * 2)})
        (ENNReal.ofReal 4 ^ b * θ ^ n * (ENNReal.ofReal e * ENNReal.ofReal (rad (j0 + i)) ^ b)) := by
      intro i
      obtain ⟨ι, hι, c, r, hsub, hr0, hsum⟩ := hcov x hx (j0 + i) (by omega)
      have hball : ∀ l, Cov b (G ∩ ball (c l) (r l))
          (ENNReal.ofReal 4 ^ b * θ ^ n * ENNReal.ofReal (r l) ^ b) := by
        intro l
        rcases (G ∩ ball (c l) (r l)).eq_empty_or_nonempty with h0 | ⟨x', hx'G, hx'b⟩
        · rw [h0]; exact (Cov.empty b).mono subset_rfl zero_le
        · have hrpos : 0 < r l := pos_of_mem_ball hx'b
          have h1 : ENNReal.ofReal (r l) ^ b ≤ ENNReal.ofReal (rad (j0 + i) / 2) ^ b := by
            calc ENNReal.ofReal (r l) ^ b ≤ ∑' l, ENNReal.ofReal (r l) ^ b :=
                  ENNReal.le_tsum (f := fun l => ENNReal.ofReal (r l) ^ b) l
              _ ≤ ENNReal.ofReal e * ENNReal.ofReal (rad (j0 + i)) ^ b := hsum
              _ ≤ ENNReal.ofReal (1 / 2) ^ b * ENNReal.ofReal (rad (j0 + i)) ^ b := by gcongr
              _ = ENNReal.ofReal (rad (j0 + i) / 2) ^ b := by
                rw [← ENNReal.mul_rpow_of_nonneg _ _ hb.le, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2
                ring
          have h2 := (ENNReal.rpow_le_rpow_iff hb).1 h1
          have hrl : r l ≤ rad (j0 + i) / 2 :=
            (ENNReal.ofReal_le_ofReal_iff (by linarith [rad_pos (j0 + i)])).1 h2
          have hk' : rad (j0 + i) ≤ rad k := rad_anti (by omega)
          refine (ih x' hx'G (2 * r l) (by linarith) (by linarith)).mono ?_ ?_
          · rintro z ⟨hzG, hzb⟩
            refine ⟨hzG, ?_⟩
            rw [mem_closedBall]
            rw [mem_ball] at hzb hx'b
            linarith [dist_triangle_right z x' (c l)]
          · rw [show 2 * (2 * r l) = 4 * r l by ring, ENNReal.ofReal_mul (by norm_num),
              ENNReal.mul_rpow_of_nonneg _ _ hb.le]
            exact le_of_eq (by ring)
      refine (Cov.iUnion hball).mono ?_ ?_
      · intro z hz
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hsub hz)
        exact mem_iUnion.2 ⟨l, hz.1, hl⟩
      · rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hsum zero_le
    refine ((Cov.single hb x).union (Cov.iUnion hsc)).mono ?_ ?_
    · rintro z ⟨hzG, hzt⟩
      by_cases hzx : z = x
      · exact Or.inl hzx
      · refine Or.inr ?_
        have hd : ‖z - x‖ ≤ rad j0 := by
          rw [mem_closedBall, dist_eq_norm] at hzt
          linarith
        obtain ⟨i, hi, hzi⟩ := mem_ann hzx hd
        refine mem_iUnion.2 ⟨i - j0, hzG, ?_⟩
        have e : j0 + (i - j0) = i := by omega
        show ‖z - x‖ ∈ Ioo (rad (j0 + (i - j0)) * (1 / 8)) (rad (j0 + (i - j0)) * 2)
        rw [e]
        exact hzi
    · rw [zero_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_rad hb j0]
      have h1 : ENNReal.ofReal (rad j0) ^ b ≤ ENNReal.ofReal (2 * t) ^ b :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hj2.le) hb.le
      calc ENNReal.ofReal 4 ^ b * θ ^ n * (ENNReal.ofReal e *
            (ENNReal.ofReal (rad j0) ^ b * (1 - ENNReal.ofReal (1 / 2) ^ b)⁻¹))
          = ENNReal.ofReal (rad j0) ^ b * θ ^ (n + 1) := by rw [pow_succ, hθ]; ring
        _ ≤ ENNReal.ofReal (2 * t) ^ b * θ ^ (n + 1) := by gcongr

/-! ### Dimension zero -/

/-- boundary points with vanishing obstacle capacities -/
def ends (U : Window) : Set ℂ :=
  {x | x ∈ frontier (points U) ∧ Tendsto (fun j => acap U x j) atTop (𝓝 0)}

theorem hausdorff_ends (U : Window) {b : ℝ} (hb : 0 < b) : μH[b] (ends U) = 0 := by
  obtain ⟨κ, hκ, hcovU⟩ := obst_cover hb
  have hq : ENNReal.ofReal (1 / 2) ^ b < 1 := by
    refine ENNReal.rpow_lt_one ?_ hb
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
  have hA : ENNReal.ofReal 4 ^ b * (1 - ENNReal.ofReal (1 / 2) ^ b)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hb.le ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne')
  have hmin : 0 < min (ENNReal.ofReal 4 ^ b * (1 - ENNReal.ofReal (1 / 2) ^ b)⁻¹)⁻¹
      (ENNReal.ofReal (1 / 2) ^ b) :=
    lt_min (ENNReal.inv_pos.2 hA) (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by norm_num))
      ENNReal.ofReal_ne_top)
  obtain ⟨e, -, he1, he2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hmin
  have heA := he2.trans_le (min_le_left _ _)
  have heq : ENNReal.ofReal e ≤ ENNReal.ofReal (1 / 2) ^ b := (he2.trans_le (min_le_right _ _)).le
  have he0 : 0 < e := ENNReal.ofReal_pos.1 he1
  set θ := ENNReal.ofReal 4 ^ b * ENNReal.ofReal e * (1 - ENNReal.ofReal (1 / 2) ^ b)⁻¹ with hθ
  have hθ1 : θ < 1 := by
    have h : θ = ENNReal.ofReal e * (ENNReal.ofReal 4 ^ b * (1 - ENNReal.ofReal (1 / 2) ^ b)⁻¹) := by
      rw [hθ]; ring
    rw [h]
    exact ENNReal.mul_lt_of_lt_div (by rwa [one_div])
  have hδ : 0 < e / κ := div_pos he0 hκ
  have hκδ : κ * (e / κ) = e := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ e hκ.ne'
  have hG : ∀ k : ℕ, μH[b] {x | x ∈ frontier (points U) ∧ ∀ i, k ≤ i → acap U x i ≤ e / κ} = 0 := by
    intro k
    set G := {x | x ∈ frontier (points U) ∧ ∀ i, k ≤ i → acap U x i ≤ e / κ} with hGdef
    have hcov : ∀ x ∈ G, ∀ i, k ≤ i → ∃ (ι : Type) (_ : Countable ι) (c : ι → ℂ) (r : ι → ℝ),
        G ∩ {z | ‖z - x‖ ∈ Ioo (rad i * (1 / 8)) (rad i * 2)} ⊆ ⋃ l, ball (c l) (r l) ∧
        (∀ l, 0 ≤ r l) ∧
        ∑' l, ENNReal.ofReal (r l) ^ b ≤ ENNReal.ofReal e * ENNReal.ofReal (rad i) ^ b := by
      intro x hx i hi
      obtain ⟨ι, hι, c, r, hsub, hr0, hsum⟩ := hcovU U x i (e / κ) hδ (hx.2 i hi)
      refine ⟨ι, hι, c, r, ?_, hr0, by rwa [hκδ] at hsum⟩
      rintro z ⟨hzG, hz⟩
      apply hsub
      show z ∈ (points U)ᶜ ∩
        closure (points (win {z | ‖z - x‖ ∈ Ioo (rad i * (1 / 8)) (rad i * 2)}))
      refine ⟨notMem_of_frontier hzG.1, subset_closure ?_⟩
      have hnc : Continuous fun z : ℂ => ‖z - x‖ :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      exact mem_interior_iff_mem_nhds.2 ((isOpen_Ioo.preimage hnc).mem_nhds hz)
    have hloc : ∀ x ∈ G, μH[b] (G ∩ closedBall x (rad k)) = 0 := by
      intro x hx
      refine hausdorff_zero hb (c := fun n => ENNReal.ofReal (2 * rad k) ^ b * θ ^ n) ?_
        (fun n => cov_iter hb heq hθ hcov n x hx (rad k) (rad_pos k) le_rfl)
      have h1 : Tendsto (fun n : ℕ => θ ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ1
      have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * rad k) ^ b) h1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hb.le ENNReal.ofReal_ne_top))
      rwa [mul_zero] at h2
    obtain ⟨T, hTG, hTc, hTU⟩ := TopologicalSpace.isOpen_biUnion_countable G
      (fun x => ball x (rad k)) (fun _ _ => isOpen_ball)
    have hsub : G ⊆ ⋃ x ∈ T, G ∩ closedBall x (rad k) := by
      intro z hz
      have h : z ∈ ⋃ x ∈ G, ball x (rad k) := mem_biUnion hz (mem_ball_self (rad_pos k))
      rw [← hTU] at h
      obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨x, hxT, hz, ball_subset_closedBall hzx⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hTc).2 fun x hx => hloc x (hTG hx))
  have hFsub : ends U ⊆ ⋃ k : ℕ, {x | x ∈ frontier (points U) ∧ ∀ i, k ≤ i → acap U x i ≤ e / κ} := by
    rintro x ⟨hx, hlim⟩
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
    exact mem_iUnion.2 ⟨k, hx, fun i hi => (hk i hi).le⟩
  exact measure_mono_null hFsub (measure_iUnion_null hG)

theorem dimH_ends (U : Window) : dimH (ends U) = 0 := by
  by_contra hne
  have hpos : 0 < dimH (ends U) := pos_iff_ne_zero.2 hne
  obtain ⟨b, -, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hpos
  have hb : 0 < b := ENNReal.ofReal_pos.1 hb1
  have h0 := hausdorff_ends U hb
  have h : dimH (ends U) ≤ ENNReal.ofReal b :=
    dimH_le_of_hausdorffMeasure_ne_top (d := b.toNNReal) (by
      rw [Real.coe_toNNReal _ hb.le, h0]
      exact ENNReal.zero_ne_top)
  exact absurd h (not_le.2 hb2)

/-- **Conjunct 1 of node 39.1** with `thinBoundary` and `boundedBudget` unfolded. -/
theorem thin (U : Window) (z : ℂ) : ∃ F ⊆ frontier (points U), dimH F = 0 ∧
    ∀ a : ℝ≥0 → ℂ, (Continuous a ∧ a 0 = z ∧ range a ⊆ points U ∧
      ∃ M, ∀ s, capacity U (a '' Icc 0 s) ≤ M) →
      ∀ w ∈ frontier (points U), MapClusterPt w atTop a → w ∈ F := by
  refine ⟨ends U, fun x hx => hx.1, dimH_ends U, ?_⟩
  rintro a ⟨ha, h0, hr, M, hM⟩ w hw hcl
  exact ⟨hw, tendsto_acap ha h0 hr hM hw hcl⟩

end IGBlueprint.Lib.N39_1Thin
