import IGBlueprint.Lib.N49_3FinSpl
import IGBlueprint.Lib.N49_3FinTop
import IGBlueprint.Lib.N6_2

/-!
# Node 49.3: two components at a split

`cutStep`: the path is read in the closed disc, with the boundary circle run through first; `threeStep` for one point of each of the
three components. `loseStep`: `threeStep` for a point of each of the two components and a point outside the closed disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_3Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Topo (isPreconnected_setOf_lt_norm)

local notation "I" => unitInterval

theorem I_mem : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp

/-! ### Curves which do not move -/

/-- A curve with clock zero has one component. -/
theorem face_const {A : Curve} (h : N1_1.Lc A = 0) (h1 : A.start ∈ frontier half) {U V : Region} (hU : U ∈ A.faces) (hV : V ∈ A.faces) :
    U = V := by
  have ht : A.trace ⊆ {A.start} := by
    rintro _ ⟨s, hs, rfl⟩
    have h2 := N6_2.const_of_clock_one h ⟨s, hs⟩
    show A.run s = A.run 0
    rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_of_mem zero_le_one hs, projIcc_left]; exact h2
  have h3 : half \ A.trace = half := by
    rw [sdiff_eq_left, Set.disjoint_right]
    intro x hx hxh
    rw [mem_singleton_iff.1 (ht hx)] at hxh
    rw [N17_2Far.isOpen_half.frontier_eq] at h1
    exact h1.2 hxh
  have hp : IsPreconnected half := N1_2.isRegion_half.2.isPreconnected
  have key : ∀ {U : Region}, U ∈ A.faces → U = half := by
    rintro _ ⟨x, hx, rfl⟩
    rw [h3] at hx ⊢
    exact hp.connectedComponentIn hx
  rw [key hU, key hV]

/-- The proper beginnings of a moving curve. -/
theorem strict_part {A : Curve} (h : 0 < N1_1.Lc A) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : (A.part 0 s).StrictPrefix A := by
  have hsI : s ∈ I := ⟨hs.1, hs.2.le⟩
  refine ⟨⟨s, hsI, rfl⟩, fun he => ?_⟩
  have h1 := N1_1.Lc_part A hsI
  rw [he] at h1
  nlinarith [hs.2]

/-! ### The path in the disc -/

def gam (A : Curve) (t : ℝ) : ℂ := toD Complex.I (A.run t)

section Path

variable {A : Curve} (hA : A.trace ⊆ closure half)
include hA

theorem run_mem {t : ℝ} (ht : t ∈ I) : A.run t ∈ closure half := hA ⟨t, ht, rfl⟩

theorem gam_cont : ContinuousOn (gam A) (Icc 0 1) :=
  (continuousOn_toD I_mem).comp (N1_2.continuousOn_run A) fun _ ht => run_mem hA ht

theorem gam_norm {t : ℝ} (ht : t ∈ I) : ‖gam A t‖ ≤ 1 := norm_toD I_mem (run_mem hA ht)

theorem toH_gam {s : ℝ} (hs : s ∈ I) : toH Complex.I '' (gam A '' Icc 0 s) = (A.part 0 s).trace := by
  rw [trace_part A hs, image_image]
  exact image_congr fun t ht => toH_toD I_mem (run_mem hA ⟨ht.1, ht.2.trans hs.2⟩)

/-- A point off the beginning of the curve is off the beginning of the path. -/
theorem not_gam {s : ℝ} (hs : s ∈ I) {x : Sph} (hx : x ∈ half) (hxt : x ∉ (A.part 0 s).trace) : toD Complex.I x ∉ gam A '' Icc 0 s := by
  rintro ⟨t, ht, h⟩
  refine hxt ?_
  rw [trace_part A hs]
  exact ⟨t, ht, toD_inj I_mem (run_mem hA ⟨ht.1, ht.2.trans hs.2⟩) (subset_closure hx) h⟩

/-- A component in the disc. -/
theorem pull_face {s : ℝ} (hs : s ∈ I) {O : Region} (hO : O ∈ (A.part 0 s).faces) :
    IsPreconnected (toD Complex.I '' O) ∧ toD Complex.I '' O ⊆ D ∧ Disjoint (toD Complex.I '' O) (gam A '' Icc 0 s) := by
  have h1 := face_sub hO
  refine ⟨(face_pre hO).image _ ((continuousOn_toD I_mem).mono fun x hx => subset_closure (h1 hx).1), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact toD_mem_D I_mem (h1 hx).1
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact not_gam hA hs (h1 hx).1 (h1 hx).2

end Path

theorem part_one (A : Curve) : A.part 0 1 = A := N1_1.part_zero_one A

theorem one_I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

/-- Two points of the disc which are joined in the disc off the path lie in one component. -/
theorem face_of_join {A : Curve} {U V : Region} (hU : U ∈ A.faces) (hV : V ∈ A.faces) {x y : Sph}
    (hx : x ∈ U) (hy : y ∈ V) {C : Set ℂ} (hC : IsPreconnected C) (h1 : C ⊆ D) (h2 : Disjoint C (gam A '' Icc 0 1))
    (hxC : toD Complex.I x ∈ C) (hyC : toD Complex.I y ∈ C) : U = V := by
  have hx' := subset_closure (face_sub hU hx).1
  have hy' := subset_closure (face_sub hV hy).1
  have h3 : toH Complex.I '' C ⊆ connectedComponentIn (half \ A.trace) x := by
    refine (hC.image _ (continuous_toH I_mem).continuousOn).subset_connectedComponentIn ⟨_, hxC, toH_toD I_mem hx'⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨toH_mem_half I_mem (h1 hz), fun h => ?_⟩
    obtain ⟨t, ht, h4⟩ := h
    refine Set.disjoint_left.1 h2 hz ⟨t, ht, ?_⟩
    unfold gam
    rw [h4, toD_toH I_mem (norm_D (h1 hz))]
  have h4 : y ∈ U := by
    rw [face_eq hU hx]; exact h3 ⟨_, hyC, toH_toD I_mem hy'⟩
  exact face_unique hU hV h4 hy

/-! ### The boundary circle first -/

/-- The boundary circle from the starting point, then the path. -/
def loopThen (A : Curve) (t : ℝ) : ℂ := if t ≤ 1/2 then gam A 0 * Complex.exp ((4 * π * t : ℝ) * Complex.I) else gam A (2 * t - 1)

theorem exp_turn : Complex.exp ((4 * π * (1/2) : ℝ) * Complex.I) = 1 := by
  rw [show ((4 * π * (1/2) : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

theorem loop_cont {A : Curve} (hA : A.trace ⊆ closure half) : ContinuousOn (loopThen A) (Icc 0 1) := by
  refine ContinuousOn.if (fun t ht => ?_) ?_ ?_
  · have h1 : t = 1/2 := by
      have h2 : t ∈ frontier (Iic (1/2 : ℝ)) := ht.2
      rwa [frontier_Iic, mem_singleton_iff] at h2
    rw [h1, exp_turn, mul_one]
    norm_num
  · exact Continuous.continuousOn (by fun_prop)
  · refine (gam_cont hA).comp (by fun_prop) fun t ht => ?_
    have h2 : t ∈ closure {t : ℝ | ¬ t ≤ 1/2} := ht.2
    have h3 : (1/2 : ℝ) ≤ t := by
      have : closure {t : ℝ | ¬ t ≤ 1/2} ⊆ Ici (1/2) := closure_minimal (fun x hx => (not_le.1 hx).le) isClosed_Ici
      exact this h2
    constructor <;> [linarith; linarith [ht.1.2]]

theorem cutStep : CutStep := by
  intro A hA1 hA U hU V hV W hW hO
  rcases (N1_1.Lc_nonneg A).eq_or_lt with h0 | h0
  · exact Or.inl (face_const h0.symm hA1 hU hV)
  obtain ⟨x, hx⟩ := face_ne hU
  obtain ⟨y, hy⟩ := face_ne hV
  obtain ⟨z, hz⟩ := face_ne hW
  let F : Fin 3 → Region := ![U, V, W]
  let p : Fin 3 → Sph := ![x, y, z]
  have hF : ∀ i, F i ∈ A.faces := by intro i; fin_cases i <;> [exact hU; exact hV; exact hW]
  have hp : ∀ i, p i ∈ F i := by intro i; fin_cases i <;> [exact hx; exact hy; exact hz]
  have hsub : ∀ i, F i ⊆ U ∪ V ∪ W := by
    intro i; fin_cases i <;> [exact fun q h => Or.inl (Or.inl h); exact fun q h => Or.inl (Or.inr h); exact fun q h => Or.inr h]
  have hstart : ‖gam A 0‖ = 1 := norm_toD_frontier I_mem hA1
  have hl1 : ∀ t : ℝ, t ≤ 1/2 → ‖loopThen A t‖ = 1 := fun t ht => by
    unfold loopThen
    rw [ite_eq_left ht, norm_mul, hstart, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hD : ∀ i, toD Complex.I (p i) ∈ D := fun i => toD_mem_D I_mem (face_sub (hF i) (hp i)).1
  obtain ⟨i, j, hij, hc⟩ := threeStep (loopThen A) (fun i => toD Complex.I (p i)) (loop_cont hA) (fun i => by
    rintro ⟨t, ht, h⟩
    by_cases h1 : t ≤ 1/2
    · have h2 := hl1 t h1
      rw [h] at h2
      exact absurd h2 (mem_ball_zero_iff.1 (hD i)).ne
    · have h2 : loopThen A t = gam A (2 * t - 1) := by unfold loopThen; rw [ite_eq_right h1]
      rw [h2] at h
      have h3 := face_sub (hF i) (hp i)
      rw [← part_one A] at h3
      exact not_gam hA one_I h3.1 h3.2 ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, h⟩) fun s hs i j => by
    have hs' : max (2 * s - 1) 0 ∈ Ico (0 : ℝ) 1 := ⟨le_max_right _ _, max_lt (by linarith [hs.2]) one_pos⟩
    obtain ⟨O, hO1, hO2⟩ := hO _ (strict_part h0 hs')
    obtain ⟨c1, c2, c3⟩ := pull_face hA ⟨hs'.1, hs'.2.le⟩ hO1
    refine c1.subset_connectedComponentIn ⟨_, hO2 (hsub i (hp i)), rfl⟩ ?_ ⟨_, hO2 (hsub j (hp j)), rfl⟩
    rintro q hq ⟨t, ht, h⟩
    by_cases h1 : t ≤ 1/2
    · have h2 := hl1 t h1
      rw [h] at h2
      exact absurd h2 (mem_ball_zero_iff.1 (c2 hq)).ne
    · have h2 : loopThen A t = gam A (2 * t - 1) := by unfold loopThen; rw [ite_eq_right h1]
      rw [h2] at h
      exact Set.disjoint_left.1 c3 hq ⟨2 * t - 1, ⟨by linarith, le_max_of_le_left (by linarith [ht.2])⟩, h⟩
  set C := connectedComponentIn (loopThen A '' Icc 0 1)ᶜ (toD Complex.I (p i)) with hC
  have hiC : toD Complex.I (p i) ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hc⟩)
  have hcirc : Disjoint C (sphere 0 1) := by
    rw [Set.disjoint_left]
    intro q hq hq1
    rw [mem_sphere_zero_iff_norm] at hq1
    refine connectedComponentIn_subset _ _ hq ?_
    have hg0 : gam A 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hstart]; exact one_ne_zero)
    have h1 : ‖q / gam A 0‖ = 1 := by rw [norm_div, hq1, hstart, div_one]
    set θ := toIcoMod Real.two_pi_pos 0 (q / gam A 0).arg with hθ
    have h2 : θ ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico _ _ _
    have h3 : Complex.exp (θ * Complex.I) = q / gam A 0 := by
      have h4 := Complex.norm_mul_exp_arg_mul_I (q / gam A 0)
      rw [h1, Complex.ofReal_one, one_mul] at h4
      rw [← h4, hθ, toIcoMod]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-toIcoDiv Real.two_pi_pos 0 (q / gam A 0).arg, ?_⟩
      push_cast
      simp only [zsmul_eq_mul]
      ring
    have hpi := Real.pi_pos
    have h5 : θ / (4 * π) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith [h2.2]
    refine ⟨θ / (4 * π), ⟨div_nonneg h2.1 (by positivity), h5.trans (by norm_num)⟩, ?_⟩
    unfold loopThen
    rw [ite_eq_left h5, mul_div_cancel₀ _ (by positivity : (4 * π : ℝ) ≠ 0), h3, mul_div_cancel₀ _ hg0]
  have hCD : C ⊆ D := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_ball ⟨_, hiC, hD i⟩ ?_
    rintro q ⟨h1, h2⟩
    have h3 : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall h1)
    exact mem_ball_zero_iff.2 (lt_of_le_of_ne h3 fun h => Set.disjoint_left.1 hcirc h2 (mem_sphere_zero_iff_norm.2 h))
  have hCg : Disjoint C (gam A '' Icc 0 1) := by
    rw [Set.disjoint_left]
    rintro q hq ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · refine Set.disjoint_left.1 hcirc hq (mem_sphere_zero_iff_norm.2 ?_)
      rw [← h1]; exact hstart
    · refine connectedComponentIn_subset _ _ hq ⟨(t + 1) / 2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      unfold loopThen
      rw [ite_eq_right (by linarith), show 2 * ((t + 1) / 2) - 1 = t by ring]
  have hfin : F i = F j := face_of_join (hF i) (hF j) (hp i) (hp j) isPreconnected_connectedComponentIn hCD hCg hiC hc
  clear_value C
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl hfin
  · exact Or.inr (Or.inl hfin)
  · exact Or.inl hfin.symm
  · exact absurd rfl hij
  · exact Or.inr (Or.inr hfin)
  · exact Or.inr (Or.inl hfin.symm)
  · exact Or.inr (Or.inr hfin.symm)
  · exact absurd rfl hij

/-! ### The last untouched boundary points -/

/-- A component without untouched boundary points is closed off the path. -/
theorem lost_closed {A : Curve} {U : Region} (hU : U ∈ A.faces) (hc : ¬ A.collarAt U) {x : Sph}
    (hx : x ∈ U) {C : Set ℂ} (hC : IsPreconnected C) (h1 : Disjoint C (gam A '' Icc 0 1)) (hxC : toD Complex.I x ∈ C) :
    C ⊆ toD Complex.I '' U := by
  have hs := face_sub hU
  have e : toD Complex.I '' U = D ∩ toH Complex.I ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨toD_mem_D I_mem (hs hy).1, by rw [mem_preimage, toH_toD I_mem (subset_closure (hs hy).1)]; exact hy⟩
    · rintro ⟨h2, h3⟩
      exact ⟨_, h3, toD_toH I_mem (norm_D h2)⟩
  have ho : IsOpen (toD Complex.I '' U) := by
    rw [e]; exact isOpen_ball.inter ((face_open hU).preimage (continuous_toH I_mem))
  refine hC.subset_of_closure_inter_subset ho ⟨_, hxC, x, hx, rfl⟩ ?_
  rintro z ⟨h2, h3⟩
  have hz : z ∉ gam A '' Icc 0 1 := Set.disjoint_left.1 h1 h3
  have h4 : ‖z‖ ≤ 1 := by
    refine mem_closedBall_zero_iff.1 (closure_minimal ?_ isClosed_closedBall h2)
    rintro _ ⟨y, hy, rfl⟩; exact mem_closedBall_zero_iff.2 (norm_toD I_mem (subset_closure (hs hy).1))
  have ht : toH Complex.I z ∉ A.trace := by
    rintro ⟨t, ht, h⟩
    refine hz ⟨t, ht, ?_⟩
    unfold gam; rw [h, toD_toH I_mem h4]
  have hcl : toH Complex.I z ∈ closure U := by
    have h5 := image_closure_subset_closure_image (continuous_toH I_mem) (mem_image_of_mem (toH Complex.I) h2)
    refine closure_mono ?_ h5
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [toH_toD I_mem (subset_closure (hs hy).1)]; exact hy
  rcases h4.eq_or_lt with h5 | h5
  · exact absurd ⟨_, ⟨toH_frontier I_mem h5, ht⟩, hcl⟩ hc
  · have h6 : toH Complex.I z ∈ half \ A.trace := ⟨toH_mem_half I_mem (mem_ball_zero_iff.2 h5), ht⟩
    have h7 : connectedComponentIn (half \ A.trace) (toH Complex.I z) ∈ A.faces := ⟨_, h6, rfl⟩
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hcl _ (face_open h7) (mem_connectedComponentIn h6)
    refine ⟨toH Complex.I z, ?_, toD_toH I_mem h4⟩
    rw [face_unique hU h7 hy2 hy1]; exact mem_connectedComponentIn h6

/-- An untouched boundary point joins the component to the outside of the disc. -/
theorem join_out {A : Curve} (hA : A.trace ⊆ closure half) {s : ℝ} (hs : s ∈ I) {O : Region} (hO : O ∈ (A.part 0 s).faces)
    (hc : (A.part 0 s).collarAt O) {x : Sph} (hx : x ∈ O) : (2 : ℂ) ∈ connectedComponentIn (gam A '' Icc 0 s)ᶜ (toD Complex.I x) := by
  have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs.2
  have hE : ∀ z ∈ gam A '' Icc 0 s, ‖z‖ ≤ 1 := by rintro _ ⟨t, ht, rfl⟩; exact gam_norm hA (hsub ht)
  obtain ⟨c1, c2, c3⟩ := pull_face hA hs hO
  have h1 : toH Complex.I '' (toD Complex.I '' O) = O := by
    rw [image_image]
    exact (image_congr fun y hy => toH_toD I_mem (subset_closure (face_sub hO hy).1)).trans (image_id' O)
  obtain ⟨q, q1, q2, q3⟩ := (collar_toH I_mem hE c2).1 (by rw [h1, toH_gam hA hs]; exact hc)
  have hcl : IsClosed (gam A '' Icc 0 s) := (isCompact_Icc.image_of_continuousOn ((gam_cont hA).mono hsub)).isClosed
  obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl q q2
  obtain ⟨y, hy1, hy2⟩ := Metric.mem_closure_iff.1 q3 r hr
  have hb : IsPreconnected (ball q r) := (convex_ball q r).isPreconnected
  have h2 : IsPreconnected (toD Complex.I '' O ∪ ball q r) :=
    c1.union y hy1 (by rw [mem_ball, dist_comm]; exact hy2) hb
  have h3 : ((1 + r/2 : ℝ) : ℂ) * q ∈ ball q r := by
    rw [mem_ball, dist_eq_norm, show ((1 + r/2 : ℝ) : ℂ) * q - q = ((r/2 : ℝ) : ℂ) * q by push_cast; ring, norm_mul, q1, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have h4 : ((1 + r/2 : ℝ) : ℂ) * q ∈ {z : ℂ | (1 : ℝ) < ‖z‖} := by
    show (1 : ℝ) < ‖((1 + r/2 : ℝ) : ℂ) * q‖
    rw [norm_mul, q1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have h5 := IsPreconnected.union _ (mem_union_right _ h3) h4 h2 (isPreconnected_setOf_lt_norm 1)
  refine h5.subset_connectedComponentIn (Or.inl (Or.inl ⟨x, hx, rfl⟩)) ?_ (Or.inr (by show (1 : ℝ) < ‖(2 : ℂ)‖; norm_num))
  rintro z ((hz | hz) | hz) hzE
  · exact Set.disjoint_left.1 c3 hz hzE
  · exact hrE hz hzE
  · exact absurd hz (not_lt.2 (hE z hzE))

theorem loseStep : LoseStep := by
  intro A hA1 hA U hU V hV hO hcU hcV
  rcases (N1_1.Lc_nonneg A).eq_or_lt with h0 | h0
  · exact face_const h0.symm hA1 hU hV
  obtain ⟨x, hx⟩ := face_ne hU
  obtain ⟨y, hy⟩ := face_ne hV
  let a : Fin 3 → ℂ := ![toD Complex.I x, toD Complex.I y, 2]
  have hoff : ∀ {W : Region} {z : Sph}, W ∈ A.faces → z ∈ W → toD Complex.I z ∉ gam A '' Icc 0 1 := fun hW hz => by
    have h3 := face_sub hW hz
    rw [← part_one A] at h3
    exact not_gam hA one_I h3.1 h3.2
  have h2off : ∀ s ∈ I, (2 : ℂ) ∉ gam A '' Icc 0 s := by
    rintro s hs ⟨t, ht, h⟩
    have h1 := gam_norm hA ⟨ht.1, ht.2.trans hs.2⟩
    rw [h] at h1; norm_num at h1
  obtain ⟨i, j, hij, hc⟩ := threeStep (gam A) a (gam_cont hA)
    (by intro i; fin_cases i <;> [exact hoff hU hx; exact hoff hV hy; exact h2off 1 one_I]) fun s hs => by
      have hsI : s ∈ I := ⟨hs.1, hs.2.le⟩
      obtain ⟨⟨O, o1, o2, o3⟩, O', p1, p2, p3⟩ := hO _ (strict_part h0 hs)
      have key : ∀ i, (2 : ℂ) ∈ connectedComponentIn (gam A '' Icc 0 s)ᶜ (a i) := by
        intro i
        fin_cases i <;> [exact join_out hA hsI o1 o3 (o2 hx); exact join_out hA hsI p1 p3 (p2 hy);
          exact mem_connectedComponentIn (h2off s hsI)]
      intro i j
      rw [connectedComponentIn_eq (key i), ← connectedComponentIn_eq (key j)]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, key j⟩)
  set C := connectedComponentIn (gam A '' Icc 0 1)ᶜ (a i) with hCdef
  have hiC : a i ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hc⟩)
  have hC1 : IsPreconnected C := isPreconnected_connectedComponentIn
  have hC2 : Disjoint C (gam A '' Icc 0 1) := Set.disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz
  clear_value C
  have kU : toD Complex.I x ∈ C → C ⊆ toD Complex.I '' U := lost_closed hU hcU hx hC1 hC2
  have kV : toD Complex.I y ∈ C → C ⊆ toD Complex.I '' V := lost_closed hV hcV hy hC1 hC2
  have k2 : ∀ {W : Region}, W ∈ A.faces → C ⊆ toD Complex.I '' W → (2 : ℂ) ∉ C := fun hW h h2 => by
    obtain ⟨z, hz, h3⟩ := h h2
    have h4 := norm_toD I_mem (subset_closure (face_sub hW hz).1)
    rw [h3] at h4; norm_num at h4
  have kE : toD Complex.I x ∈ C → toD Complex.I y ∈ C → U = V := fun h1 h2 => by
    obtain ⟨z, hz, h3⟩ := kU h1 h2
    have h4 : z = y := toD_inj I_mem (subset_closure (face_sub hU hz).1) (subset_closure (face_sub hV hy).1) h3
    exact face_unique hU hV (h4 ▸ hz) hy
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact kE hiC hc
  · exact absurd hc (k2 hU (kU hiC))
  · exact kE hc hiC
  · exact absurd rfl hij
  · exact absurd hc (k2 hV (kV hiC))
  · exact absurd hiC (k2 hU (kU hc))
  · exact absurd hiC (k2 hV (kV hc))
  · exact absurd rfl hij

end IGBlueprint.Lib.N49_3Fin
