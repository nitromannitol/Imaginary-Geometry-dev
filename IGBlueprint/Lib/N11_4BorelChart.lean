import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N1_1Aut
import IGBlueprint.Lib.CurveBorel

/-! # Node 11.4: the normalised chart of a region depends in a Borel way on its complement

A closed set is coded by the set of members of a countable basis of connected open sets that it
meets. The chart of the unit disk onto the component at `u` which sends `0` to `u` with positive
derivative is unique, and the pairs (code, such a chart) form a Borel set, so the chart is a Borel
function of the code (Lusin and Souslin). The three boundary values then fix a disk automorphism,
whose parameters are chosen coordinate by coordinate. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N11_4BorelChart
open IGBlueprint
open IGBlueprint.Lib.HydroBdry IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.CurveBorel QuantumZipper.CA
open scoped ComplexConjugate Real
local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := sphMetric
local instance : SecondCountableTopology Sph := sph_secondCountable

/-- The component of the complement of `K` at the point `u`. -/
def region (K : Set Sph) (u : ℂ) : Set Sph := connectedComponentIn Kᶜ (pt u)
/-- A chart of `U` with the three boundary values `a`, `b`, `c` at `0`, `1` and infinity. -/
def Normal (U : Set Sph) (a b c : Sph) (f : SphereMap) : Prop :=
  Extended f half U ∧ f (pt 0) = a ∧ f (pt 1) = b ∧ f pole = c

/-! ## Disk automorphisms -/

/-- The automorphism of the unit disk with parameters `(q, l)`. -/
def mob (p : ℂ × ℂ) (z : ℂ) : ℂ := p.2 * (z - p.1) / (1 - conj p.1 * z)

def Par : Set (ℂ × ℂ) := ball 0 1 ×ˢ sphere 0 1

def mobInv (p : ℂ × ℂ) : ℂ × ℂ := (-(p.2 * p.1), conj p.2)

section Mob
variable {p : ℂ × ℂ} (hp : p ∈ Par)
include hp

lemma par_q : ‖p.1‖ < 1 := mem_ball_zero_iff.1 hp.1

lemma par_l : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.1 hp.2

lemma par_ll : conj p.2 * p.2 = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, par_l hp]
  simp

lemma mob_den {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 - conj p.1 * z ≠ 0 := by
  intro h
  have h1 : ‖conj p.1 * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖p.1‖ * ‖z‖ ≤ ‖p.1‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact par_q hp
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

omit hp in
lemma normSq_identity (q z : ℂ) :
    Complex.normSq (1 - conj q * z) - Complex.normSq (z - q)
      = (1 - Complex.normSq q) * (1 - Complex.normSq z) := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

lemma normSq_par : Complex.normSq p.1 < 1 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_lt_one₀ (norm_nonneg _) (par_q hp) two_ne_zero

lemma norm_mob_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖mob p z‖ ≤ 1 := by
  rw [mob, norm_div, norm_mul, par_l hp, one_mul, div_le_one (norm_pos_iff.2 (mob_den hp hz))]
  have hz' : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  have h : Complex.normSq (z - p.1) ≤ Complex.normSq (1 - conj p.1 * z) := by
    have := normSq_identity p.1 z
    have : 0 ≤ (1 - Complex.normSq p.1) * (1 - Complex.normSq z) :=
      mul_nonneg (by linarith [normSq_par hp]) (by linarith)
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma norm_mob_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖mob p z‖ < 1 := by
  rw [mob, norm_div, norm_mul, par_l hp, one_mul,
    div_lt_one (norm_pos_iff.2 (mob_den hp hz.le))]
  have hz' : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have h : Complex.normSq (z - p.1) < Complex.normSq (1 - conj p.1 * z) := by
    have := normSq_identity p.1 z
    have : 0 < (1 - Complex.normSq p.1) * (1 - Complex.normSq z) :=
      mul_pos (by linarith [normSq_par hp]) (by linarith)
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma mobInv_mem : mobInv p ∈ Par := by
  constructor
  · rw [mem_ball_zero_iff]
    simp only [mobInv, norm_neg, norm_mul, par_l hp, one_mul]
    exact par_q hp
  · rw [mem_sphere_zero_iff_norm]
    simp only [mobInv, Complex.norm_conj, par_l hp]

lemma mobInv_mobInv : mobInv (mobInv p) = p := by
  refine Prod.ext ?_ (Complex.conj_conj _)
  show -(conj p.2 * -(p.2 * p.1)) = p.1
  rw [mul_neg, neg_neg, ← mul_assoc, par_ll hp, one_mul]

lemma mob_inv {z : ℂ} (hz : ‖z‖ ≤ 1) : mob (mobInv p) (mob p z) = z := by
  have hd := mob_den hp hz
  have hq := mob_den hp (par_q hp).le
  set v := (z - p.1) / (1 - conj p.1 * z) with hv
  have hm : mob p z = p.2 * v := by rw [mob, hv, mul_div_assoc]
  have e : mob (mobInv p) (mob p z) = (v + p.1) / (1 + conj p.1 * v) := by
    rw [hm]
    simp only [mob, mobInv, map_neg, map_mul]
    rw [show conj p.2 * (p.2 * v - -(p.2 * p.1)) = (conj p.2 * p.2) * (v + p.1) by ring,
      show 1 - -(conj p.2 * conj p.1) * (p.2 * v) = 1 + (conj p.2 * p.2) * (conj p.1 * v) by ring,
      par_ll hp, one_mul, one_mul]
  have h1 : v + p.1 = z * (1 - conj p.1 * p.1) / (1 - conj p.1 * z) := by
    rw [hv, div_add' _ _ _ hd]
    ring
  have h2 : 1 + conj p.1 * v = (1 - conj p.1 * p.1) / (1 - conj p.1 * z) := by
    rw [hv, ← mul_div_assoc, one_add_div hd]
    ring
  rw [e, h1, h2, div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ _ hq]

lemma mob_inv' {z : ℂ} (hz : ‖z‖ ≤ 1) : mob p (mob (mobInv p) z) = z := by
  have := mob_inv (mobInv_mem hp) hz
  rwa [mobInv_mobInv hp] at this

omit hp in
lemma mob_self (p : ℂ × ℂ) : mob p p.1 = 0 := by simp [mob]

lemma mobInv_zero : mob (mobInv p) 0 = p.1 := by
  have := mob_inv hp (par_q hp).le
  rwa [mob_self] at this

lemma differentiableAt_mob {z : ℂ} (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (mob p) z :=
  ((differentiableAt_id.sub_const p.1).const_mul p.2).div
    ((differentiableAt_id.const_mul (conj p.1)).const_sub 1) (mob_den hp hz)

lemma continuousOn_mob : ContinuousOn (mob p) (closedBall 0 1) := fun _ hz =>
  (differentiableAt_mob hp (mem_closedBall_zero_iff.1 hz)).continuousAt.continuousWithinAt

lemma hasDerivAt_mobInv : HasDerivAt (mob (mobInv p)) (conj p.2 * (1 - p.1 * conj p.1)) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => conj p.2 * (z - -(p.2 * p.1))) (conj p.2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).sub_const (-(p.2 * p.1))).const_mul (conj p.2)
  have h2 : HasDerivAt (fun z : ℂ => 1 - conj (-(p.2 * p.1)) * z) (-conj (-(p.2 * p.1))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (conj (-(p.2 * p.1)))).const_sub 1
  have h := h1.div h2 (by simp)
  refine h.congr_deriv ?_
  simp only [mul_zero, sub_zero, one_pow, div_one, mul_one, zero_sub, neg_neg, map_neg, map_mul]
  have := par_ll hp
  linear_combination (-(conj p.2) * p.1 * conj p.1) * this

omit hp in
lemma mob_ext {p p' : ℂ × ℂ} (hp : p ∈ Par) (hp' : p' ∈ Par)
    (h : ∀ z : ℂ, ‖z‖ < 1 → mob p z = mob p' z) : p = p' := by
  have h1 : p'.1 = p.1 := by
    have h0 := h p'.1 (par_q hp')
    rw [mob_self p', mob, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · have := par_l hp
        rw [h0, norm_zero] at this
        exact absurd this zero_ne_one
      · exact sub_eq_zero.1 h0
    · exact absurd h0 (mob_den hp (par_q hp').le)
  obtain ⟨z, hz, hne⟩ : ∃ z : ℂ, ‖z‖ < 1 ∧ z ≠ p.1 := by
    by_cases h0 : p.1 = 0
    · exact ⟨1 / 2, by norm_num, by rw [h0]; norm_num⟩
    · exact ⟨0, by simp, fun h => h0 h.symm⟩
  have h2 := h z hz
  rw [mob, mob, h1, mul_div_assoc, mul_div_assoc] at h2
  exact Prod.ext h1.symm
    (mul_right_cancel₀ (div_ne_zero (sub_ne_zero.2 hne) (mob_den hp hz.le)) h2)

end Mob

/-! ## Maps of the closed disk -/

abbrev E := C(closedBall (0 : ℂ) 1, Sph)

local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩

/-- The radial retraction of the plane onto the closed disk. -/
def cl (z : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(max 1 ‖z‖)⁻¹ • z, by
    have h0 : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
      inv_mul_le_one₀ h0]
    exact le_max_right _ _⟩

lemma cl_of {z : ℂ} (hz : ‖z‖ ≤ 1) : (cl z : ℂ) = z := by
  show (max 1 ‖z‖)⁻¹ • z = z
  rw [max_eq_left hz, inv_one, one_smul]

lemma continuous_cl : Continuous cl := by
  refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀
    (continuous_const.max continuous_norm) fun z => ?_) continuous_id) _
  exact (lt_max_of_lt_left one_pos : (0 : ℝ) < max 1 ‖z‖).ne'

def gx (g : E) (z : ℂ) : Sph := g (cl z)

lemma continuous_gx (g : E) : Continuous (gx g) := g.continuous.comp continuous_cl

lemma continuous_gx₂ : Continuous fun x : E × ℂ => gx x.1 x.2 :=
  continuous_eval.comp (continuous_fst.prodMk (continuous_cl.comp continuous_snd))

lemma measurable_gx_const (z : ℂ) : Measurable fun g : E => gx g z :=
  (continuous_eval_const (cl z)).measurable

lemma gx_coe (g : E) (x : closedBall (0 : ℂ) 1) : gx g x = g x :=
  congrArg g (Subtype.ext (cl_of (mem_closedBall_zero_iff.1 x.2)))

lemma gx_ext {g g' : E} (h : EqOn (gx g) (gx g') (ball 0 1)) : g = g' := by
  have h' : EqOn (gx g) (gx g') (closedBall 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact h.closure (continuous_gx g) (continuous_gx g')
  ext1 x
  rw [← gx_coe g x, ← gx_coe g' x]
  exact h' x.2

/-! ## The code of a closed set -/

lemma exists_basis : ∃ B : ℕ → Set Sph, (∀ n, IsOpen (B n)) ∧ (∀ n, IsPreconnected (B n)) ∧
    ∀ x : Sph, ∀ O : Set Sph, IsOpen O → x ∈ O → ∃ n, x ∈ B n ∧ B n ⊆ O := by
  set 𝒞 : Set (Set Sph) := insert ∅ (⋃ s ∈ TopologicalSpace.countableBasis Sph,
    (fun x => connectedComponentIn s x) '' s) with h𝒞
  have hC : 𝒞.Countable := by
    refine (Countable.biUnion (TopologicalSpace.countable_countableBasis Sph)
      fun s hs => ?_).insert _
    have hso : IsOpen s := TopologicalSpace.isOpen_of_mem_countableBasis hs
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := id) ?_ ?_ ?_
    · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne
      refine disjoint_left.2 fun z hzx hzy => hne ?_
      exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
    · rintro _ ⟨x, _, rfl⟩
      exact hso.connectedComponentIn
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨B, hB⟩ := hC.exists_eq_range ⟨∅, mem_insert _ _⟩
  have hmem : ∀ n, B n ∈ 𝒞 := fun n => hB ▸ mem_range_self n
  have hop : ∀ C ∈ 𝒞, IsOpen C ∧ IsPreconnected C := by
    intro C hC
    rcases mem_insert_iff.1 hC with rfl | hC
    · exact ⟨isOpen_empty, isPreconnected_empty⟩
    · obtain ⟨s, hs, x, _, rfl⟩ := mem_iUnion₂.1 hC
      exact ⟨(TopologicalSpace.isOpen_of_mem_countableBasis hs).connectedComponentIn,
        isPreconnected_connectedComponentIn⟩
  refine ⟨B, fun n => (hop _ (hmem n)).1, fun n => (hop _ (hmem n)).2, fun x O hO hx => ?_⟩
  obtain ⟨s, hs, hxs, hsO⟩ :=
    (TopologicalSpace.isBasis_countableBasis Sph).exists_subset_of_mem_open hx hO
  have : connectedComponentIn s x ∈ 𝒞 :=
    mem_insert_of_mem _ (mem_iUnion₂.2 ⟨s, hs, x, hxs, rfl⟩)
  rw [hB] at this
  obtain ⟨n, hn⟩ := this
  exact ⟨n, hn ▸ mem_connectedComponentIn hxs, hn ▸ (connectedComponentIn_subset _ _).trans hsO⟩

def B : ℕ → Set Sph := Classical.choose exists_basis

lemma B_open (n : ℕ) : IsOpen (B n) := (Classical.choose_spec exists_basis).1 n

lemma B_pre (n : ℕ) : IsPreconnected (B n) := (Classical.choose_spec exists_basis).2.1 n

lemma B_basis (x : Sph) (O : Set Sph) (hO : IsOpen O) (hx : x ∈ O) : ∃ n, x ∈ B n ∧ B n ⊆ O :=
  (Classical.choose_spec exists_basis).2.2 x O hO hx

open Classical in
def code (K : Set Sph) (n : ℕ) : Bool := decide ((K ∩ B n).Nonempty)

lemma code_false {K : Set Sph} {n : ℕ} : code K n = false ↔ B n ⊆ Kᶜ := by
  simp only [code, decide_eq_false_iff_not, not_nonempty_iff_eq_empty]
  rw [subset_compl_iff_disjoint_left, disjoint_iff_inter_eq_empty]

def reach (u : ℂ) (κ : ℕ → Bool) : ℕ → ℕ → Prop
  | 0, n => κ n = false ∧ pt u ∈ B n
  | k + 1, n => reach u κ k n ∨ (κ n = false ∧ ∃ i, reach u κ k i ∧ (B i ∩ B n).Nonempty)

def Reached (u : ℂ) (κ : ℕ → Bool) (n : ℕ) : Prop := ∃ k, reach u κ k n

/-- The open set read from a code. -/
def Ur (u : ℂ) (κ : ℕ → Bool) : Set Sph := ⋃ n ∈ {n | Reached u κ n}, B n

lemma mem_Ur {u : ℂ} {κ : ℕ → Bool} {x : Sph} : x ∈ Ur u κ ↔ ∃ n, Reached u κ n ∧ x ∈ B n := by
  simp [Ur]

lemma isOpen_Ur (u : ℂ) (κ : ℕ → Bool) : IsOpen (Ur u κ) := isOpen_biUnion fun n _ => B_open n

lemma chain {u : ℂ} {κ : ℕ → Bool} {k n : ℕ} (h : reach u κ k n) :
    ∃ S : Set Sph, IsPreconnected S ∧ pt u ∈ S ∧ B n ⊆ S ∧ S ⊆ Ur u κ ∧
      S ⊆ ⋃ n ∈ {n | κ n = false}, B n := by
  induction k generalizing n with
  | zero =>
    have h' : reach u κ 0 n := h
    exact ⟨B n, B_pre n, h.2, subset_rfl, fun x hx => mem_Ur.2 ⟨n, ⟨0, h'⟩, hx⟩,
      subset_biUnion_of_mem (u := B) (show n ∈ {n | κ n = false} from h.1)⟩
  | succ k ih =>
    have h' : reach u κ (k + 1) n := h
    rcases h with h | ⟨hn, i, hi, x, hxi, hxn⟩
    · exact ih h
    · obtain ⟨S, hS, huS, hBS, hSU, hSK⟩ := ih hi
      refine ⟨S ∪ B n, hS.union x (hBS hxi) hxn (B_pre n), Or.inl huS, subset_union_right,
        union_subset hSU fun y hy => mem_Ur.2 ⟨n, ⟨k + 1, h'⟩, hy⟩, union_subset hSK ?_⟩
      exact subset_biUnion_of_mem (u := B) (show n ∈ {n | κ n = false} from hn)

lemma Ur_pre (u : ℂ) (κ : ℕ → Bool) : IsPreconnected (Ur u κ) := by
  refine isPreconnected_of_forall (pt u) fun y hy => ?_
  obtain ⟨n, ⟨k, hk⟩, hyn⟩ := mem_Ur.1 hy
  obtain ⟨S, hS, huS, hBS, hSU, -⟩ := chain hk
  exact ⟨S, hSU, huS, hBS hyn, hS⟩

lemma region_eq {K : Set Sph} (hK : IsClosed K) (u : ℂ) : region K u = Ur u (code K) := by
  apply Subset.antisymm
  · intro x hx
    have hu : pt u ∈ Kᶜ := connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩
    have hC : IsOpen (region K u) := hK.isOpen_compl.connectedComponentIn
    have hsubK : region K u ⊆ Kᶜ := connectedComponentIn_subset _ _
    obtain ⟨m, hm, hms⟩ := B_basis (pt u) _ hC (mem_connectedComponentIn hu)
    have hm0 : pt u ∈ Ur u (code K) :=
      mem_Ur.2 ⟨m, ⟨0, code_false.2 (hms.trans hsubK), hm⟩, hm⟩
    set V : Set Sph := ⋃ n ∈ {n | B n ⊆ region K u ∧ Disjoint (B n) (Ur u (code K))}, B n with hV
    have hsub : region K u ⊆ Ur u (code K) ∪ V := by
      intro y hy
      by_cases h : y ∈ Ur u (code K)
      · exact Or.inl h
      obtain ⟨n, hn, hns⟩ := B_basis y _ hC hy
      refine Or.inr (mem_biUnion (x := n) ⟨hns, disjoint_left.2 fun z hz hzU => h ?_⟩ hn)
      obtain ⟨i, ⟨k, hi⟩, hzi⟩ := mem_Ur.1 hzU
      exact mem_Ur.2 ⟨n, ⟨k + 1, Or.inr ⟨code_false.2 (hns.trans hsubK), i, hi, z, hzi, hz⟩⟩, hn⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_Ur _ _)
      (isOpen_biUnion fun n _ => B_open n)
      (disjoint_iUnion₂_right.2 fun n hn => hn.2.symm) hsub
      ⟨pt u, mem_connectedComponentIn hu, hm0⟩ hx
  · intro x hx
    obtain ⟨n, ⟨k, hk⟩, hxn⟩ := mem_Ur.1 hx
    obtain ⟨S, hS, huS, hBS, -, hSK⟩ := chain hk
    exact hS.subset_connectedComponentIn huS
      (hSK.trans (iUnion₂_subset fun n hn => code_false.1 hn)) (hBS hxn)

lemma measurable_reached (u : ℂ) (n : ℕ) : MeasurableSet {κ : ℕ → Bool | Reached u κ n} := by
  have h0 : ∀ n : ℕ, MeasurableSet {κ : ℕ → Bool | κ n = false} := fun n =>
    measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  have h : ∀ k n, MeasurableSet {κ : ℕ → Bool | reach u κ k n} := by
    intro k
    induction k with
    | zero =>
      intro n
      exact (h0 n).inter (MeasurableSet.const (pt u ∈ B n))
    | succ k ih =>
      intro n
      refine (ih n).union ((h0 n).inter ?_)
      show MeasurableSet {κ : ℕ → Bool | ∃ i, reach u κ k i ∧ (B i ∩ B n).Nonempty}
      rw [setOf_exists]
      exact MeasurableSet.iUnion fun i => (ih i).inter (MeasurableSet.const _)
  show MeasurableSet {κ : ℕ → Bool | ∃ k, reach u κ k n}
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun k => h k n

/-! ## Holomorphy and the derivative as Borel conditions -/

def Hol (g : E) : Prop :=
  ∀ z ∈ ball (0 : ℂ) 1, gx g z ≠ pole → DifferentiableAt ℂ (fun ζ => value (gx g ζ)) z

lemma measurable_value : Measurable value := by
  refine measurable_of_continuousOn_compl_singleton pole fun x hx => ?_
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  exact (continuousAt_value z).continuousWithinAt

def cau (c : ℂ) (r : ℝ) (w : ℂ) (g : E) : ℂ :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ ζ in C(c, r), (ζ - w)⁻¹ • value (gx g ζ)

lemma measurable_cau (c : ℂ) (r : ℝ) (w : ℂ) : Measurable (cau c r w) := by
  have h1 : Measurable fun x : E × ℝ => deriv (circleMap c r) x.2 := by
    have : Continuous fun θ => deriv (circleMap c r) θ := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 r).mul continuous_const
    exact this.measurable.comp measurable_snd
  have h2 : Measurable fun x : E × ℝ => (circleMap c r x.2 - w)⁻¹ :=
    (((continuous_circleMap c r).measurable.comp measurable_snd).sub_const w).inv
  have h3 : Measurable fun x : E × ℝ => value (gx x.1 (circleMap c r x.2)) :=
    measurable_value.comp (continuous_gx₂.comp
      (continuous_fst.prodMk ((continuous_circleMap c r).comp continuous_snd))).measurable
  have h : StronglyMeasurable (Function.uncurry fun (g : E) (θ : ℝ) =>
      deriv (circleMap c r) θ • ((circleMap c r θ - w)⁻¹ • value (gx g (circleMap c r θ)))) :=
    (h1.smul (h2.smul h3)).stronglyMeasurable
  have i1 := (h.integral_prod_right (ν := volume.restrict (Ioc 0 (2 * π)))).measurable
  have i2 := (h.integral_prod_right (ν := volume.restrict (Ioc (2 * π) 0))).measurable
  unfold cau circleIntegral intervalIntegral
  exact (i1.sub i2).const_smul ((2 * π * Complex.I : ℂ)⁻¹)

lemma measurable_hol : MeasurableSet {g : E | Hol g} := by
  set d := TopologicalSpace.denseSeq ℂ with hd
  have key : {g : E | Hol g} = ⋂ i : ℕ, ⋂ m : ℕ, {g : E |
      closedBall (d i) (1 / (m + 1)) ⊆ ball 0 1 →
        (∃ z ∈ closedBall (d i) (1 / (m + 1)), gx g z = pole) ∨
        ∀ j, d j ∈ ball (d i) (1 / (m + 1)) →
          cau (d i) (1 / (m + 1)) (d j) g = value (gx g (d j))} := by
    ext g
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · intro h i m hsub
      by_cases hp : ∃ z ∈ closedBall (d i) (1 / (m + 1)), gx g z = pole
      · exact Or.inl hp
      refine Or.inr fun j hj => ?_
      push Not at hp
      have hdi : ∀ z ∈ closedBall (d i) (1 / (m + 1)),
          DifferentiableAt ℂ (fun ζ => value (gx g ζ)) z := fun z hz => h z (hsub hz) (hp z hz)
      exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        countable_empty hj (fun z hz => (hdi z hz).continuousAt.continuousWithinAt)
        fun x hx => hdi x (ball_subset_closedBall hx.1)
    · intro h z hz hpz
      have hO : IsOpen (ball (0 : ℂ) 1 ∩ gx g ⁻¹' {pole}ᶜ) :=
        isOpen_ball.inter (isOpen_compl_singleton.preimage (continuous_gx g))
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO z ⟨hz, hpz⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
      set r : ℝ := 1 / (m + 1) with hr
      have hr0 : 0 < r := by positivity
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z hr0
      rw [← hd] at hi
      have hcb : closedBall (d i) r ⊆ ball (0 : ℂ) 1 ∩ gx g ⁻¹' {pole}ᶜ := by
        refine Subset.trans (fun y hy => ?_) hεO
        rw [mem_ball]
        calc dist y z ≤ dist y (d i) + dist (d i) z := dist_triangle _ _ _
          _ < ε := by
            rw [dist_comm (d i)]
            have := mem_closedBall.1 hy
            linarith
      rcases h i m (fun y hy => (hcb hy).1) with ⟨y, hy, hyp⟩ | hcau
      · exact absurd hyp (hcb hy).2
      have hG : ∀ y ∈ closedBall (d i) r, ContinuousAt (fun ζ => value (gx g ζ)) y := by
        intro y hy
        obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (hcb hy).2
        have h1 : ContinuousAt value (gx g y) := hv ▸ continuousAt_value v
        exact h1.comp (f := gx g) (continuous_gx g).continuousAt
      have hci : CircleIntegrable (fun ζ => value (gx g ζ)) (d i) r :=
        ContinuousOn.circleIntegrable hr0.le fun y hy =>
          (hG y (sphere_subset_closedBall hy)).continuousWithinAt
      set R : NNReal := ⟨r, hr0.le⟩ with hR
      have hps := hasFPowerSeriesOn_cauchy_integral (R := R) (c := d i)
        (f := fun ζ => value (gx g ζ)) hci (show (0 : NNReal) < R from hr0)
      have hF : DifferentiableOn ℂ (fun w => (2 * π * Complex.I : ℂ)⁻¹ •
          ∮ ζ in C(d i, r), (ζ - w)⁻¹ • value (gx g ζ)) (ball (d i) r) := by
        have := hps.differentiableOn
        rwa [Metric.eball_coe] at this
      have heq : EqOn (fun w => (2 * π * Complex.I : ℂ)⁻¹ •
          ∮ ζ in C(d i, r), (ζ - w)⁻¹ • value (gx g ζ)) (fun ζ => value (gx g ζ))
          (ball (d i) r) := by
        refine EqOn.of_subset_closure (s := ball (d i) r ∩ range d) ?_ hF.continuousOn
          (fun y hy => (hG y (ball_subset_closedBall hy)).continuousWithinAt) inter_subset_left
          ((TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter isOpen_ball)
        rintro _ ⟨hw, j, rfl⟩
        exact hcau j hw
      have hzb : z ∈ ball (d i) r := mem_ball.2 hi
      exact (hF.differentiableAt (isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq
        (heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzb))
  rw [key]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun m => ?_
  by_cases hsub : closedBall (d i) (1 / (m + 1)) ⊆ ball 0 1
  swap
  · simp only [hsub, false_implies, setOf_true, MeasurableSet.univ]
  simp only [hsub, true_implies]
  refine MeasurableSet.union (s₁ := {g : E | ∃ z ∈ closedBall (d i) (1 / (m + 1)), gx g z = pole})
    ?_ ?_
  · have ho : IsOpen {g : E | MapsTo g (cl '' closedBall (d i) (1 / (m + 1))) {pole}ᶜ} :=
      ContinuousMap.isOpen_setOf_mapsTo ((isCompact_closedBall _ _).image continuous_cl)
        isOpen_compl_singleton
    refine MeasurableSet.of_compl ?_
    convert ho.measurableSet using 1
    ext g
    simp [MapsTo, gx]
  · show MeasurableSet {g : E | ∀ j, d j ∈ ball (d i) (1 / (m + 1)) →
      cau (d i) (1 / (m + 1)) (d j) g = value (gx g (d j))}
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun (measurable_cau _ _ _)
      (measurable_value.comp (measurable_gx_const _))

def dg (g : E) : ℂ :=
  limUnder atTop fun n : ℕ => (value (gx g (1 / ((n : ℂ) + 2))) - value (gx g 0)) * ((n : ℂ) + 2)

lemma measurable_dg : Measurable dg := by
  refine (StronglyMeasurable.limUnder fun n : ℕ => ?_).measurable
  exact (((measurable_value.comp (measurable_gx_const _)).sub
    (measurable_value.comp (measurable_gx_const _))).mul_const _).stronglyMeasurable

lemma dg_eq {g : E} (h : DifferentiableAt ℂ (fun ζ => value (gx g ζ)) 0) :
    dg g = deriv (fun ζ => value (gx g ζ)) 0 := by
  refine Tendsto.limUnder_eq ?_
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    · have : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
      exact one_div_ne_zero this
  refine (h.hasDerivAt.tendsto_slope_zero.comp ht).congr fun n => ?_
  simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv]
  ring

/-! ## The charts normalised at `u` -/

def Good (u : ℂ) (x : (ℕ → Bool) × E) : Prop :=
  gx x.2 0 = pt u ∧
  (∀ n, Reached u x.1 n → ∀ z ∈ sphere (0 : ℂ) 1, gx x.2 z ∉ B n) ∧
  (∀ j : ℕ, ∃ F : Finset ℕ, (∀ n ∈ F, Reached u x.1 n) ∧
    ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (j + 2)), gx x.2 z ∈ ⋃ n ∈ F, B n) ∧
  (∀ j m : ℕ, ∀ y ∈ closedBall (0 : ℂ) (1 - 1 / (j + 2)),
    ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (j + 2)), 1 / ((m : ℝ) + 1) ≤ dist y z →
      gx x.2 y ≠ gx x.2 z) ∧
  Hol x.2 ∧ 0 < (dg x.2).re ∧ (dg x.2).im = 0

lemma measurable_good (u : ℂ) : MeasurableSet {x : (ℕ → Bool) × E | Good u x} := by
  have hR : ∀ n, MeasurableSet {x : (ℕ → Bool) × E | Reached u x.1 n} := fun n =>
    measurable_fst (measurable_reached u n)
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))))
  · exact measurableSet_eq_fun ((measurable_gx_const 0).comp measurable_snd) measurable_const
  · show MeasurableSet {x : (ℕ → Bool) × E |
      ∀ n, Reached u x.1 n → ∀ z ∈ sphere (0 : ℂ) 1, gx x.2 z ∉ B n}
    rw [setOf_forall]
    refine MeasurableSet.iInter fun n => ?_
    have hc : IsClosed {g : E | ∀ z ∈ sphere (0 : ℂ) 1, gx g z ∉ B n} := by
      simp only [setOf_forall]
      exact isClosed_biInter fun z _ =>
        (B_open n).isClosed_compl.preimage (continuous_eval_const (cl z))
    have : {x : (ℕ → Bool) × E | Reached u x.1 n → ∀ z ∈ sphere (0 : ℂ) 1, gx x.2 z ∉ B n}
        = {x | Reached u x.1 n}ᶜ ∪ Prod.snd ⁻¹' {g : E | ∀ z ∈ sphere (0 : ℂ) 1, gx g z ∉ B n} := by
      ext x
      exact imp_iff_not_or
    rw [this]
    exact (hR n).compl.union (measurable_snd hc.measurableSet)
  · show MeasurableSet {x : (ℕ → Bool) × E | ∀ j : ℕ, ∃ F : Finset ℕ,
      (∀ n ∈ F, Reached u x.1 n) ∧
      ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (j + 2)), gx x.2 z ∈ ⋃ n ∈ F, B n}
    rw [setOf_forall]
    refine MeasurableSet.iInter fun j => ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun F => MeasurableSet.inter
      (s₁ := {x : (ℕ → Bool) × E | ∀ n ∈ F, Reached u x.1 n}) ?_ ?_
    · simp only [setOf_forall]
      exact MeasurableSet.biInter F.countable_toSet fun n _ => hR n
    · have ho : IsOpen {g : E |
          MapsTo g (cl '' closedBall (0 : ℂ) (1 - 1 / (j + 2))) (⋃ n ∈ F, B n)} :=
        ContinuousMap.isOpen_setOf_mapsTo ((isCompact_closedBall _ _).image continuous_cl)
          (isOpen_biUnion fun n _ => B_open n)
      have e : {x : (ℕ → Bool) × E |
            ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (j + 2)), gx x.2 z ∈ ⋃ n ∈ F, B n}
          = Prod.snd ⁻¹' {g : E |
            MapsTo g (cl '' closedBall (0 : ℂ) (1 - 1 / (j + 2))) (⋃ n ∈ F, B n)} := by
        ext x
        simp only [mem_setOf_eq, mem_preimage, mapsTo_image_iff]
        exact Iff.rfl
      show MeasurableSet {x : (ℕ → Bool) × E |
        ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (j + 2)), gx x.2 z ∈ ⋃ n ∈ F, B n}
      rw [e]
      exact measurable_snd ho.measurableSet
  · show MeasurableSet {x : (ℕ → Bool) × E | ∀ j m : ℕ,
      ∀ y ∈ closedBall (0 : ℂ) (1 - 1 / (j + 2)),
      ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (j + 2)), 1 / ((m : ℝ) + 1) ≤ dist y z →
        gx x.2 y ≠ gx x.2 z}
    simp only [setOf_forall (ι := ℕ)]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun m => ?_
    set P : Set (ℂ × ℂ) := (closedBall (0 : ℂ) (1 - 1 / (j + 2)) ×ˢ
      closedBall (0 : ℂ) (1 - 1 / (j + 2))) ∩ {p | 1 / ((m : ℝ) + 1) ≤ dist p.1 p.2} with hP
    have hPc : IsCompact P :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
        (isClosed_le continuous_const continuous_dist)
    have : CompactSpace P := isCompact_iff_compactSpace.1 hPc
    have hc : IsClosed (Prod.fst '' {y : E × P | gx y.1 y.2.1.1 = gx y.1 y.2.1.2}) := by
      refine isClosedMap_fst_of_compactSpace _ (isClosed_eq ?_ ?_)
      · exact continuous_gx₂.comp (continuous_fst.prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
      · exact continuous_gx₂.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    convert measurable_snd (α := ℕ → Bool) hc.measurableSet.compl using 1
    ext x
    simp only [mem_setOf_eq, mem_preimage, mem_compl_iff, mem_image, Prod.exists, Subtype.exists,
      exists_and_right, exists_eq_right, not_exists]
    constructor
    · intro h y z hm heq
      exact h y hm.1.1 z hm.1.2 hm.2 heq
    · intro h y hy z hz hd heq
      exact h y z ⟨⟨hy, hz⟩, hd⟩ heq
  · exact measurable_snd measurable_hol
  · exact measurableSet_lt measurable_const
      (Complex.measurable_re.comp (measurable_dg.comp measurable_snd))
  · exact measurableSet_eq_fun (Complex.measurable_im.comp (measurable_dg.comp measurable_snd))
      measurable_const

lemma exists_level {r : ℝ} (hr : r < 1) : ∃ j : ℕ, r ≤ 1 - 1 / (j + 2) := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
  refine ⟨j, ?_⟩
  have : (1 : ℝ) / (j + 2) ≤ 1 / (j + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

lemma level_lt (j : ℕ) : 1 - 1 / ((j : ℝ) + 2) < 1 := by
  have : (0 : ℝ) < 1 / (j + 2) := by positivity
  linarith

lemma good_inj {u : ℂ} {κ : ℕ → Bool} {g : E} (h : Good u (κ, g)) : InjOn (gx g) (ball 0 1) := by
  intro y hy z hz he
  by_contra hne
  obtain ⟨j, hj⟩ := exists_level (max_lt (mem_ball_zero_iff.1 hy) (mem_ball_zero_iff.1 hz))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
  exact h.2.2.2.1 j m y (mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hj)) z
    (mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hj)) hm.le he

lemma good_mem {u : ℂ} {κ : ℕ → Bool} {g : E} (h : Good u (κ, g)) {z : ℂ} (hz : ‖z‖ < 1) :
    gx g z ∈ Ur u κ := by
  obtain ⟨j, hj⟩ := exists_level hz
  obtain ⟨F, hF, hsub⟩ := h.2.2.1 j
  obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 (hsub z (mem_closedBall_zero_iff.2 hj))
  exact mem_Ur.2 ⟨n, hF n hn, hzn⟩

/-! ## Local holomorphy on the sphere -/

open Classical in
/-- A coordinate of the sphere which is finite near `y`. -/
def chartJ (y : Sph) : Sph ≃ₜ Sph := if y = pole then toPole 0 else Homeomorph.refl Sph

lemma chartJ_ne (y : Sph) : chartJ y y ≠ pole := by
  unfold chartJ
  split_ifs with h
  · rw [h, toPole_pole]
    exact pt_ne_pole _
  · exact h

lemma value_inj {x y : Sph} (hx : x ≠ pole) (hy : y ≠ pole) (h : value x = value y) : x = y := by
  obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
  exact congrArg _ h

lemma pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rfl

lemma local_holo {g : E} (hh : Hol g) (hi : InjOn (gx g) (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ s : Set ℂ, IsOpen s ∧ z ∈ s ∧ s ⊆ ball 0 1 ∧
      (∀ ζ ∈ s, chartJ (gx g z) (gx g ζ) ≠ pole) ∧
      DifferentiableOn ℂ (fun ζ => value (chartJ (gx g z) (gx g ζ))) s := by
  by_cases hp : gx g z = pole
  swap
  · have hJ : chartJ (gx g z) = Homeomorph.refl Sph := if_neg hp
    rw [hJ]
    refine ⟨ball 0 1 ∩ gx g ⁻¹' {pole}ᶜ,
      isOpen_ball.inter (isOpen_compl_singleton.preimage (continuous_gx g)), ⟨hz, hp⟩,
      inter_subset_left, fun ζ hζ => hζ.2, fun ζ hζ => ?_⟩
    exact (hh ζ hζ.1 hζ.2).differentiableWithinAt
  have hJ : chartJ (gx g z) = toPole 0 := if_pos hp
  rw [hJ]
  set s : Set ℂ := ball 0 1 ∩ gx g ⁻¹' {pt 0}ᶜ with hs
  have hso : IsOpen s := isOpen_ball.inter (isOpen_compl_singleton.preimage (continuous_gx g))
  have hzs : z ∈ s := ⟨hz, by
    show gx g z ≠ pt 0
    rw [hp]
    exact (pt_ne_pole 0).symm⟩
  have hne : ∀ ζ ∈ s, toPole 0 (gx g ζ) ≠ pole := by
    intro ζ hζ h
    rw [← toPole_self 0] at h
    exact hζ.2 ((toPole 0).injective h)
  refine ⟨s, hso, hzs, inter_subset_left, hne, ?_⟩
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hso.mem_nhds hzs)).1 ⟨fun ζ hζ => ?_, ?_⟩
  · have hζp : gx g ζ ≠ pole := fun h => hζ.2 (hi hζ.1.1 hz (h.trans hp.symm))
    have hopen : IsOpen (s ∩ gx g ⁻¹' {pole}ᶜ) :=
      hso.inter (isOpen_compl_singleton.preimage (continuous_gx g))
    have heq : (fun η => value (toPole 0 (gx g η))) =ᶠ[𝓝 ζ] fun η => (value (gx g η))⁻¹ := by
      filter_upwards [hopen.mem_nhds ⟨hζ.1, hζp⟩] with η hη
      obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hη.2
      have hv0 : v ≠ 0 := by
        intro h0
        apply hη.1.2
        show gx g η = pt 0
        rw [← hv, h0]
        rfl
      have : toPole 0 (pt v) = pt v⁻¹ := by
        rw [toPole_apply_pt, sub_zero, invert_pt_of_ne hv0]
      rw [← hv]
      show value (toPole 0 (pt v)) = (value (pt v))⁻¹
      rw [this, value_pt, value_pt]
    have hv0 : value (gx g ζ) ≠ 0 := by
      intro h0
      apply hζ.1.2
      show gx g ζ = pt 0
      rw [← pt_value hζp, h0]
    exact ((hh ζ hζ.1.1 hζp).fun_inv hv0 |>.congr_of_eventuallyEq heq).differentiableWithinAt
  · have h1 : ContinuousAt value (toPole 0 (gx g z)) := by
      rw [hp, toPole_pole]
      exact continuousAt_value 0
    exact h1.comp (f := fun ζ => toPole 0 (gx g ζ))
      ((toPole 0).continuous.comp (continuous_gx g)).continuousAt

lemma local_inj {g : E} (hi : InjOn (gx g) (ball 0 1)) (J : Sph ≃ₜ Sph) {s : Set ℂ}
    (hs : s ⊆ ball 0 1) (hne : ∀ ζ ∈ s, J (gx g ζ) ≠ pole) :
    InjOn (fun ζ => value (J (gx g ζ))) s := fun _ hx _ hy h =>
  hi (hs hx) (hs hy) (J.injective (value_inj (hne _ hx) (hne _ hy) h))

lemma open_image {g : E} (hh : Hol g) (hi : InjOn (gx g) (ball 0 1)) {O : Set ℂ} (hO : IsOpen O)
    (hOb : O ⊆ ball 0 1) : IsOpen (gx g '' O) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, hso, hzs, hsb, hne, hd⟩ := local_holo hh hi (hOb hz)
  set J := chartJ (gx g z) with hJ
  have hV : IsOpen ((fun ζ => value (J (gx g ζ))) '' (s ∩ O)) :=
    isOpen_image_of_injOn' (hso.inter hO) (hd.mono inter_subset_left)
      ((local_inj hi J hsb hne).mono inter_subset_left)
  refine ⟨J ⁻¹' (pt '' ((fun ζ => value (J (gx g ζ))) '' (s ∩ O))), ?_,
    (OnePoint.isOpenMap_coe _ hV).preimage J.continuous,
    ⟨_, ⟨z, ⟨hzs, hz⟩, rfl⟩, pt_value (hne z hzs)⟩⟩
  rintro x ⟨_, ⟨ζ, hζ, rfl⟩, hx⟩
  exact ⟨ζ, hζ.2, J.injective (((pt_value (hne ζ hζ.1)).symm.trans hx))⟩

lemma good_image {u : ℂ} {κ : ℕ → Bool} {g : E} (h : Good u (κ, g)) :
    gx g '' ball 0 1 = Ur u κ := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact good_mem h (mem_ball_zero_iff.1 hz)
  have hV := open_image h.2.2.2.2.1 (good_inj h) isOpen_ball subset_rfl
  have hC : IsClosed (gx g '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image (continuous_gx g)).isClosed
  refine (Ur_pre u κ).subset_left_of_subset_union hV hC.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_ ?_
  · intro x hx
    by_cases hx' : x ∈ gx g '' closedBall 0 1
    swap
    · exact Or.inr hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · exact Or.inl ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
    · obtain ⟨n, hn, hxn⟩ := mem_Ur.1 hx
      exact absurd hxn (h.2.1 n hn z (mem_sphere_zero_iff_norm.2 heq))
  · exact ⟨gx g 0, good_mem h (by simp), 0, mem_ball_self one_pos, rfl⟩

lemma differentiableOn_invFunOn {G : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hg : DifferentiableOn ℂ G s) (hi : InjOn G s) :
    DifferentiableOn ℂ (Function.invFunOn G s) (G '' s) := by
  rintro w ⟨z0, hz0, rfl⟩
  have han : AnalyticAt ℂ G z0 := hg.analyticAt (hs.mem_nhds hz0)
  have hd : HasStrictDerivAt G (deriv G z0) z0 := han.hasStrictDerivAt
  have hne : deriv G z0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi hz0
  set loc := hd.localInverse G (deriv G z0) z0 hne with hloc
  have h1 : ∀ᶠ y in 𝓝 (G z0), G (loc y) = y :=
    (hd.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have h2 : Tendsto loc (𝓝 (G z0)) (𝓝 z0) :=
    (hd.hasStrictFDerivAt_equiv hne).localInverse_tendsto
  have h3 : Function.invFunOn G s =ᶠ[𝓝 (G z0)] loc := by
    filter_upwards [h1, h2.eventually (hs.mem_nhds hz0)] with y hy hm
    have hex : ∃ a ∈ s, G a = y := ⟨_, hm, hy⟩
    exact hi (Function.invFunOn_mem hex) hm ((Function.invFunOn_eq hex).trans hy.symm)
  exact ((hd.to_localInverse hne).hasDerivAt.differentiableAt.congr_of_eventuallyEq
    h3).differentiableWithinAt

/-- The transition between two normalised charts with the same code. -/
lemma transition {u : ℂ} {κ : ℕ → Bool} {g g' : E} (h : Good u (κ, g)) (h' : Good u (κ, g')) :
    ∃ t : ℂ → ℂ, DifferentiableOn ℂ t (ball 0 1) ∧ MapsTo t (ball 0 1) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, gx g' (t z) = gx g z := by
  set t : ℂ → ℂ := fun z => Function.invFunOn (gx g') (ball 0 1) (gx g z) with ht
  have hex : ∀ z ∈ ball (0 : ℂ) 1, ∃ a ∈ ball (0 : ℂ) 1, gx g' a = gx g z := by
    intro z hz
    have : gx g z ∈ gx g' '' ball 0 1 := by
      rw [good_image h', ← good_image h]
      exact mem_image_of_mem _ hz
    exact this
  have hm : MapsTo t (ball 0 1) (ball 0 1) := fun z hz => Function.invFunOn_mem (hex z hz)
  have he : ∀ z ∈ ball (0 : ℂ) 1, gx g' (t z) = gx g z := fun z hz => Function.invFunOn_eq (hex z hz)
  refine ⟨t, fun z hz => ?_, hm, he⟩
  have hcont : ContinuousAt t z := by
    refine (nhds_basis_opens (t z)).tendsto_right_iff.2 fun O ⟨htO, hO⟩ => ?_
    have hOb : IsOpen (gx g' '' (O ∩ ball 0 1)) :=
      open_image h'.2.2.2.2.1 (good_inj h') (hO.inter isOpen_ball) inter_subset_right
    have hmem : gx g z ∈ gx g' '' (O ∩ ball 0 1) := ⟨t z, ⟨htO, hm hz⟩, he z hz⟩
    filter_upwards [(continuous_gx g).continuousAt.preimage_mem_nhds (hOb.mem_nhds hmem),
      isOpen_ball.mem_nhds hz] with ζ hζ hζb
    obtain ⟨y, hy, hye⟩ := hζ
    have : y = t ζ := good_inj h' hy.2 (hm hζb) (hye.trans (he ζ hζb).symm)
    exact this ▸ hy.1
  obtain ⟨s, hso, hzs, hsb, hne, hd⟩ := local_holo h.2.2.2.2.1 (good_inj h) hz
  obtain ⟨s', hso', hzs', hsb', hne', hd'⟩ := local_holo h'.2.2.2.2.1 (good_inj h') (hm hz)
  rw [he z hz] at hne' hd'
  set J := chartJ (gx g z) with hJ
  set G : ℂ → ℂ := fun ζ => value (J (gx g' ζ)) with hG
  set H : ℂ → ℂ := fun ζ => value (J (gx g ζ)) with hH
  have hGi : InjOn G s' := local_inj (good_inj h') J hsb' hne'
  have hHG : H z = G (t z) := by simp only [hH, hG, he z hz]
  have hmem : H z ∈ G '' s' := hHG ▸ mem_image_of_mem G hzs'
  have hGo : IsOpen (G '' s') := isOpen_image_of_injOn' hso' hd' hGi
  have hinv := (differentiableOn_invFunOn hso' hd' hGi).differentiableAt (hGo.mem_nhds hmem)
  have hHd := hd.differentiableAt (hso.mem_nhds hzs)
  have heq : t =ᶠ[𝓝 z] Function.invFunOn G s' ∘ H := by
    filter_upwards [hcont.preimage_mem_nhds (hso'.mem_nhds hzs'), isOpen_ball.mem_nhds hz]
      with ζ hζ hζb
    have h1 : H ζ = G (t ζ) := by simp only [hH, hG, he ζ hζb]
    show t ζ = Function.invFunOn G s' (H ζ)
    rw [h1]
    exact (hGi.leftInvOn_invFunOn hζ).symm
  exact ((hinv.comp z hHd).congr_of_eventuallyEq heq).differentiableWithinAt

lemma good_unique {u : ℂ} {κ : ℕ → Bool} {g g' : E} (h : Good u (κ, g)) (h' : Good u (κ, g')) :
    g = g' := by
  obtain ⟨t, htd, htm, hte⟩ := transition h h'
  obtain ⟨k, hkd, hkm, hke⟩ := transition h' h
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg0 : gx g 0 = gx g' 0 := h.1.trans h'.1.symm
  have ht0 : t 0 = 0 := good_inj h' (htm h0) h0 ((hte 0 h0).trans hg0)
  have hk0 : k 0 = 0 := good_inj h (hkm h0) h0 ((hke 0 h0).trans hg0.symm)
  have hkt : ∀ w ∈ ball (0 : ℂ) 1, k (t w) = w := fun w hw =>
    good_inj h (hkm (htm hw)) hw ((hke _ (htm hw)).trans (hte w hw))
  have htk : ∀ w ∈ ball (0 : ℂ) 1, t (k w) = w := fun w hw =>
    good_inj h' (htm (hkm hw)) hw ((hte _ (hkm hw)).trans (hke w hw))
  obtain ⟨l, hl⟩ := IGBlueprint.Lib.N1_1.rot_of_disc htd htm ht0 hkd hkm hk0 hkt
  obtain ⟨m, hm⟩ := IGBlueprint.Lib.N1_1.rot_of_disc hkd hkm hk0 htd htm ht0 htk
  have hle : ∀ (f : ℂ → ℂ) (c : ℂ), MapsTo f (ball 0 1) (ball 0 1) →
      (∀ w ∈ ball (0 : ℂ) 1, f w = c * w) → ‖c‖ ≤ 1 := by
    intro f c hf hfc
    by_contra hc
    rw [not_le] at hc
    have hw : ((‖c‖⁻¹ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, norm_inv, norm_norm]
      exact inv_lt_one_of_one_lt₀ hc
    have := mem_ball_zero_iff.1 (hf hw)
    rw [hfc _ hw, norm_mul, Complex.norm_real, norm_inv, norm_norm,
      mul_inv_cancel₀ (one_pos.trans hc).ne'] at this
    exact lt_irrefl _ this
  have hl1 := hle t l htm hl
  have hm1 := hle k m hkm hm
  have hml : m * l = 1 := by
    have hw : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      norm_num
    have := hkt _ hw
    rw [hm _ (htm hw), hl _ hw, ← mul_assoc] at this
    exact mul_right_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) (this.trans (one_mul _).symm)
  have hln : ‖l‖ = 1 := by
    refine le_antisymm hl1 ?_
    calc (1 : ℝ) = ‖m‖ * ‖l‖ := by rw [← norm_mul, hml, norm_one]
      _ ≤ 1 * ‖l‖ := mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
      _ = ‖l‖ := one_mul _
  have hfin : ∀ g₁ : E, ∀ κ₁, Good u (κ₁, g₁) →
      HasDerivAt (fun ζ => value (gx g₁ ζ)) (dg g₁) 0 := by
    intro g₁ κ₁ h₁
    have hd : DifferentiableAt ℂ (fun ζ => value (gx g₁ ζ)) 0 :=
      h₁.2.2.2.2.1 0 h0 (by
        rw [show gx g₁ 0 = pt u from h₁.1]
        exact pt_ne_pole _)
    rw [dg_eq hd]
    exact hd.hasDerivAt
  have hder : dg g = dg g' * l := by
    have h1 : HasDerivAt (fun ζ => l * ζ) l 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul l
    have h2 : HasDerivAt ((fun ζ => value (gx g' ζ)) ∘ fun ζ => l * ζ) (dg g' * l) 0 := by
      refine HasDerivAt.comp 0 ?_ h1
      rw [mul_zero]
      exact hfin g' κ h'
    have heq : (fun ζ => value (gx g ζ)) =ᶠ[𝓝 0]
        (fun ζ => value (gx g' ζ)) ∘ fun ζ => l * ζ := by
      filter_upwards [isOpen_ball.mem_nhds h0] with ζ hζ
      show value (gx g ζ) = value (gx g' (l * ζ))
      rw [← hl ζ hζ, hte ζ hζ]
    exact (hfin g κ h).unique (h2.congr_of_eventuallyEq heq)
  have hreal : ∀ g₁ : E, ∀ κ₁, Good u (κ₁, g₁) → ((dg g₁).re : ℂ) = dg g₁ := fun g₁ κ₁ h₁ =>
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im]; exact h₁.2.2.2.2.2.2.symm)
  have ha : 0 < (dg g).re := h.2.2.2.2.2.1
  have hb : 0 < (dg g').re := h'.2.2.2.2.2.1
  have hl_eq : l = (((dg g).re / (dg g').re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, hreal g κ h, hreal g' κ h', hder, mul_div_cancel_left₀]
    intro h0'
    rw [h0', Complex.zero_re] at hb
    exact lt_irrefl _ hb
  have hl_one : l = 1 := by
    rw [hl_eq, Complex.norm_real, Real.norm_of_nonneg (div_pos ha hb).le] at hln
    rw [hl_eq, hln, Complex.ofReal_one]
  refine gx_ext fun z hz => ?_
  rw [← hte z hz, hl z hz, hl_one, one_mul]

/-- The chart normalised at `u` is a Borel function of the code. -/
theorem exists_measurable_chart (u : ℂ) : ∃ Ψ : (ℕ → Bool) → E, Measurable Ψ ∧
    ∀ κ g, Good u (κ, g) → Ψ κ = g := by
  have hG := measurable_good u
  have : StandardBorelSpace {x : (ℕ → Bool) × E | Good u x} := hG.standardBorel
  have hinj : Function.Injective
      (fun x : {x : (ℕ → Bool) × E | Good u x} => x.1.1) := by
    rintro ⟨⟨κ, g⟩, h⟩ ⟨⟨κ', g'⟩, h'⟩ (rfl : κ = κ')
    have := good_unique h h'
    subst this
    rfl
  have hemb := (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  obtain ⟨Ψ, hΨ, he⟩ := hemb.exists_measurable_extend
    (g := fun x : {x : (ℕ → Bool) × E | Good u x} => x.1.2)
    (measurable_snd.comp measurable_subtype_coe) (fun _ => ⟨ContinuousMap.const _ pole⟩)
  exact ⟨Ψ, hΨ, fun κ g h => congrFun he ⟨(κ, g), h⟩⟩

/-! ## The choice of the automorphism -/

lemma measurableSet_exists_zero {Z X : Type*} [MeasurableSpace Z] [MetricSpace X]
    (F : Z → X → ℝ) (hm : ∀ x, Measurable fun z => F z x) (h0 : ∀ z x, 0 ≤ F z x) (C : Set X)
    (hC : IsCompact C) (hc : ∀ z, ContinuousOn (F z) C) :
    MeasurableSet {z | ∃ x ∈ C, F z x = 0} := by
  obtain ⟨D, hDC, hDc, hCD⟩ := hC.isSeparable.exists_countable_dense_subset
  have : {z | ∃ x ∈ C, F z x = 0} = ⋂ n : ℕ, ⋃ x ∈ D, {z | F z x < 1 / ((n : ℝ) + 1)} := by
    ext z
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hF⟩ n
      have : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.1 (hCD hx)
      have h1 : ∀ᶠ y in 𝓝[D] x, F z y < 1 / ((n : ℝ) + 1) := by
        refine ((hc z x hx).mono hDC).eventually_lt_const ?_
        rw [hF]
        positivity
      obtain ⟨y, hy, hyD⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨y, hyD, hy⟩
    · intro h
      choose x hxD hxF using h
      obtain ⟨a, ha, φ, hφ, hlim⟩ := hC.tendsto_subseq fun n => hDC (hxD n)
      refine ⟨a, ha, ?_⟩
      have h1 : Tendsto (fun n => F z (x (φ n))) atTop (𝓝 (F z a)) :=
        (hc z a ha).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hDC (hxD _)⟩)
      have h2 : Tendsto (fun n => F z (x (φ n))) atTop (𝓝 0) :=
        squeeze_zero (fun n => h0 _ _) (fun n => (hxF (φ n)).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc fun x _ =>
    measurableSet_lt (hm x) measurable_const

section Select
variable {Z : Type*} [MeasurableSpace Z] (F : Z → ℂ × ℂ → ℝ)
  (hm : ∀ p, Measurable fun z => F z p) (h0 : ∀ z p, 0 ≤ F z p) (hc : ∀ z, ContinuousOn (F z) Par)

def Zs (z : Z) : Set (ℂ × ℂ) := {p | p ∈ Par ∧ F z p = 0}

include hm h0 hc in
lemma measurable_meets (S : Set (ℂ × ℂ)) (hS : IsClosed S) :
    MeasurableSet {z | ∃ p ∈ Zs F z, p ∈ S} := by
  set P : ℕ → Set (ℂ × ℂ) := fun m => closedBall 0 (1 - 1 / (m + 2)) ×ˢ sphere 0 1 with hP
  have hPP : ∀ m, P m ⊆ Par := fun m => prod_mono (closedBall_subset_ball (level_lt m)) subset_rfl
  have : {z | ∃ p ∈ Zs F z, p ∈ S} = ⋃ m, {z | ∃ p ∈ P m ∩ S, F z p = 0} := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨hp, hF⟩, hpS⟩
      obtain ⟨m, hm'⟩ := exists_level (par_q hp)
      exact ⟨m, p, ⟨⟨mem_closedBall_zero_iff.2 hm', hp.2⟩, hpS⟩, hF⟩
    · rintro ⟨m, p, ⟨hpP, hpS⟩, hF⟩
      exact ⟨p, ⟨hPP m hpP, hF⟩, hpS⟩
  rw [this]
  exact MeasurableSet.iUnion fun m => measurableSet_exists_zero F hm h0 _
    (((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).inter_right hS)
    fun z => (hc z).mono (inter_subset_left.trans (hPP m))

include hm h0 hc in
lemma measurable_sInf (f : ℂ × ℂ → ℝ) (hf : Continuous f) (hb : ∀ p ∈ Par, -1 ≤ f p) :
    Measurable fun z => sInf (f '' Zs F z) := by
  refine measurable_of_Iio fun t => ?_
  have : (fun z => sInf (f '' Zs F z)) ⁻¹' Iio t =
      ({z | ∃ p ∈ Zs F z, p ∈ (univ : Set (ℂ × ℂ))}ᶜ ∩ {_z | 0 < t}) ∪
        ⋃ k : ℕ, {z | ∃ p ∈ Zs F z, p ∈ {p | f p ≤ t - 1 / ((k : ℝ) + 1)}} := by
    ext z
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq,
      mem_univ, and_true, mem_iUnion]
    have hbdd : BddBelow (f '' Zs F z) := ⟨-1, by
      rintro _ ⟨p, hp, rfl⟩
      exact hb p hp.1⟩
    rcases (Zs F z).eq_empty_or_nonempty with he | hne
    · simp [he, Real.sInf_empty]
    rw [csInf_lt_iff hbdd (hne.image f)]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hlt⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      exact Or.inr ⟨k, p, hp, by linarith⟩
    · rintro (⟨h, -⟩ | ⟨k, p, hp, hle⟩)
      · exact absurd hne h
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨_, mem_image_of_mem f hp, by linarith⟩
  rw [this]
  exact ((measurable_meets F hm h0 hc _ isClosed_univ).compl.inter (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun k => measurable_meets F hm h0 hc _ (isClosed_le hf continuous_const))

include hm h0 hc in
/-- A Borel function which takes the value of the zero wherever the zero is unique. -/
lemma exists_select : ∃ s : Z → ℂ × ℂ, Measurable s ∧ ∀ z p, Zs F z = {p} → s z = p := by
  have hb1 : ∀ p ∈ Par, ∀ f : ℂ → ℝ, (∀ w, |f w| ≤ ‖w‖) → -1 ≤ f p.1 ∧ -1 ≤ f p.2 := by
    intro p hp f hf
    have h1 := abs_le.1 (hf p.1)
    have h2 := abs_le.1 (hf p.2)
    rw [par_l hp] at h2
    exact ⟨by linarith [h1.1, par_q hp], h2.1⟩
  have m1 := measurable_sInf F hm h0 hc (fun p => p.1.re) (Complex.continuous_re.comp continuous_fst)
    fun p hp => (hb1 p hp _ Complex.abs_re_le_norm).1
  have m2 := measurable_sInf F hm h0 hc (fun p => p.1.im) (Complex.continuous_im.comp continuous_fst)
    fun p hp => (hb1 p hp _ Complex.abs_im_le_norm).1
  have m3 := measurable_sInf F hm h0 hc (fun p => p.2.re) (Complex.continuous_re.comp continuous_snd)
    fun p hp => (hb1 p hp _ Complex.abs_re_le_norm).2
  have m4 := measurable_sInf F hm h0 hc (fun p => p.2.im) (Complex.continuous_im.comp continuous_snd)
    fun p hp => (hb1 p hp _ Complex.abs_im_le_norm).2
  have mc : ∀ {a b : Z → ℝ}, Measurable a → Measurable b →
      Measurable fun z => (a z : ℂ) + (b z : ℂ) * Complex.I := fun ha hb =>
    (Complex.measurable_ofReal.comp ha).add ((Complex.measurable_ofReal.comp hb).mul_const _)
  refine ⟨_, (mc m1 m2).prodMk (mc m3 m4), fun z p h => ?_⟩
  simp only [h, image_singleton, csInf_singleton, Complex.re_add_im, Prod.mk.eta]

end Select

/-! ## The disk model of a half plane chart -/

lemma half_eq : half = T.symm '' disc := by
  rw [← T_image_half]
  exact (T.toEquiv.symm_image_image half).symm

lemma symm_mem_half {ζ : ℂ} (h : ‖ζ‖ < 1) : T.symm (pt ζ) ∈ half := by
  rw [half_eq]
  exact mem_image_of_mem _ ⟨ζ, mem_ball_zero_iff.2 h, rfl⟩

lemma symm_mem_closure {ζ : ℂ} (h : ‖ζ‖ ≤ 1) : T.symm (pt ζ) ∈ closure half := by
  rw [half_eq, ← T.symm.image_closure]
  refine mem_image_of_mem _ ?_
  have : pt ζ ∈ pt '' closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 h)
  exact image_closure_subset_closure_image OnePoint.continuous_coe this

lemma T_of_closure {x : Sph} (hx : x ∈ closure half) : ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ T x = pt ζ := by
  have h : T x ∈ closure disc := by
    rw [← T_image_half, ← T.image_closure]
    exact mem_image_of_mem _ hx
  obtain ⟨ζ, hζ, he⟩ := closure_disc_subset h
  exact ⟨ζ, mem_closedBall_zero_iff.1 hζ, he.symm⟩

lemma T_of_half {x : Sph} (hx : x ∈ half) : ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ T x = pt ζ := by
  have h : T x ∈ disc := by
    rw [← T_image_half]
    exact mem_image_of_mem _ hx
  obtain ⟨ζ, hζ, he⟩ := h
  exact ⟨ζ, mem_ball_zero_iff.1 hζ, he.symm⟩

lemma symm_T {x : Sph} {ζ : ℂ} (h : T x = pt ζ) : T.symm (pt ζ) = x := by
  rw [← h, T.symm_apply_apply]

lemma symm_pt {ζ : ℂ} (h : ‖ζ‖ < 1) : T.symm (pt ζ) = pt (cayleyInv ζ) := by
  have h1 : ζ ≠ 1 := by
    rintro rfl
    rw [norm_one] at h
    exact lt_irrefl _ h
  rw [T.symm_apply_eq, T_pt (ne_neg_I_iff.1 (cayleyInv_ne_neg_I h1)), cayley_cayleyInv h1]

lemma normal_congr {U : Set Sph} {a b c : Sph} {f g : SphereMap} (h : EqOn g f (closure half))
    (x0 : pt 0 ∈ closure half) (x1 : pt 1 ∈ closure half) (x2 : pole ∈ closure half)
    (hf : Normal U a b c f) : Normal U a b c g := by
  obtain ⟨⟨⟨hH, hU, hbij, hco, hd⟩, hcl⟩, h0, h1, h2⟩ := hf
  have h' : EqOn g f half := h.mono subset_closure
  refine ⟨⟨⟨hH, hU, hbij.congr h'.symm, hco.congr h', fun w hw hne => ?_⟩, hcl.congr h⟩,
    (h x0).trans h0, (h x1).trans h1, (h x2).trans h2⟩
  refine (hd w hw (h' hw ▸ hne)).congr_of_eventuallyEq ?_
  filter_upwards [(hH.1.preimage OnePoint.continuous_coe).mem_nhds hw] with y hy
  exact congrArg value (h' hy)

/-- A normalised chart of the disk, read in the half plane after a disk automorphism. -/
lemma extended_of_good {u : ℂ} {κ : ℕ → Bool} {g : E} (h : Good u (κ, g))
    (hU : IsRegion (Ur u κ)) {p : ℂ × ℂ} (hp : p ∈ Par) :
    Extended (fun x => gx g (mob p (value (T x)))) half (Ur u κ) := by
  have hm : MapsTo (fun x => value (T x)) half (ball 0 1) := by
    intro x hx
    obtain ⟨ζ, hζ, he⟩ := T_of_half hx
    simp only [he, value_pt]
    exact mem_ball_zero_iff.2 hζ
  have hbij1 : BijOn (fun x => value (T x)) half (ball 0 1) := by
    refine ⟨hm, fun x hx y hy he => ?_, fun ζ hζ => ?_⟩
    · obtain ⟨a, _, ha⟩ := T_of_half hx
      obtain ⟨b, _, hb⟩ := T_of_half hy
      simp only [ha, hb, value_pt] at he
      exact T.injective (by rw [ha, hb, he])
    · refine ⟨T.symm (pt ζ), symm_mem_half (mem_ball_zero_iff.1 hζ), ?_⟩
      simp only [T.apply_symm_apply, value_pt]
  have hbij2 : BijOn (mob p) (ball 0 1) (ball 0 1) := by
    refine ⟨fun z hz => mem_ball_zero_iff.2 (norm_mob_lt hp (mem_ball_zero_iff.1 hz)),
      fun y hy z hz he => ?_, fun w hw => ?_⟩
    · rw [← mob_inv hp (mem_ball_zero_iff.1 hy).le, he, mob_inv hp (mem_ball_zero_iff.1 hz).le]
    · exact ⟨mob (mobInv p) w, mem_ball_zero_iff.2
        (norm_mob_lt (mobInv_mem hp) (mem_ball_zero_iff.1 hw)),
        mob_inv' hp (mem_ball_zero_iff.1 hw).le⟩
  have hbij3 : BijOn (gx g) (ball 0 1) (Ur u κ) :=
    good_image h ▸ (good_inj h).bijOn_image
  have hcont : ContinuousOn (fun x => gx g (mob p (value (T x)))) (closure half) := by
    refine (continuous_gx g).comp_continuousOn ((continuousOn_mob hp).comp (fun x hx => ?_)
      fun x hx => ?_)
    · obtain ⟨ζ, _, he⟩ := T_of_closure hx
      have h1 : ContinuousAt value (T x) := he ▸ continuousAt_value ζ
      exact (h1.comp (f := T) T.continuous.continuousAt).continuousWithinAt
    · obtain ⟨ζ, hζ, he⟩ := T_of_closure hx
      simp only [he, value_pt]
      exact mem_closedBall_zero_iff.2 hζ
  refine ⟨⟨isRegion_half', hU, hbij3.comp (hbij2.comp hbij1), hcont.mono subset_closure,
    fun w hw hne => ?_⟩, hcont⟩
  have hwH : w ∈ QuantumZipper.H := by
    obtain ⟨w', hw', he⟩ := hw
    exact pt_injective he ▸ hw'
  have hwI : w + Complex.I ≠ 0 := mem_H_ne hwH
  have hcay : ‖cayley w‖ < 1 := mem_ball_zero_iff.1 (cayley_mem_ball hwH)
  have hval : value (T (pt w)) = cayley w := by rw [T_pt hwI, value_pt]
  have hmc : ‖mob p (cayley w)‖ < 1 := norm_mob_lt hp hcay
  have hd1 : DifferentiableAt ℂ (fun ζ => value (gx g ζ)) (mob p (cayley w)) := by
    refine h.2.2.2.2.1 _ (mem_ball_zero_iff.2 hmc) ?_
    simpa only [hval] using hne
  have hd2 := (differentiableAt_mob hp hcay.le).comp w (differentiableAt_cayley hwI)
  refine (hd1.comp w hd2).congr_of_eventuallyEq ?_
  have ho : IsOpen {y : ℂ | y + Complex.I ≠ 0} :=
    isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
  filter_upwards [ho.mem_nhds hwI] with y hy
  show value (gx g (mob p (value (T (pt y))))) = value (gx g (mob p (cayley y)))
  rw [T_pt hy, value_pt]

/-- **Borel choice of the chart.** Wherever the normalised chart exists and is unique on the closed
half plane, the chosen map is it. -/
theorem exists_borel_chart {Z : Type*} [MeasurableSpace Z] (K : Z → Set Sph)
    (hK : ∀ z, IsClosed (K z))
    (hKm : ∀ V : Set Sph, IsOpen V → MeasurableSet {z | (K z ∩ V).Nonempty}) (u : ℂ)
    (a b c : Z → Sph) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    ∃ Φ : Z → SphereMap, (Measurable fun x : Z × Sph => Φ x.1 x.2) ∧
      ∀ z, (∃ f, Normal (region (K z) u) (a z) (b z) (c z) f) →
        (∀ f g, Normal (region (K z) u) (a z) (b z) (c z) f →
          Normal (region (K z) u) (a z) (b z) (c z) g → EqOn f g (closure half)) →
        Normal (region (K z) u) (a z) (b z) (c z) (Φ z) := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_measurable_chart u
  set κ : Z → ℕ → Bool := fun z => code (K z) with hκ
  have hκm : Measurable κ := by
    refine measurable_pi_iff.2 fun n => measurable_to_bool ?_
    have : (fun z => κ z n) ⁻¹' {true} = {z | (K z ∩ B n).Nonempty} := by
      ext z
      simp [hκ, code]
    rw [this]
    exact hKm _ (B_open n)
  -- the three boundary points in the disk
  set τ0 : ℂ := cayley 0 with hτ0
  set τ1 : ℂ := cayley 1 with hτ1
  have h0τ : ‖τ0‖ ≤ 1 := mem_closedBall_zero_iff.1 (cayley_mem_closedBall (by
    show (0 : ℝ) ≤ (0 : ℂ).im
    simp))
  have h1τ : ‖τ1‖ ≤ 1 := mem_closedBall_zero_iff.1 (cayley_mem_closedBall (by
    show (0 : ℝ) ≤ (1 : ℂ).im
    simp))
  have h2τ : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hT0 : T (pt 0) = pt τ0 := T_pt (by simp)
  have hT1 : T (pt 1) = pt τ1 := T_pt (by
    intro h
    have := congrArg Complex.im h
    simp at this)
  have hT2 : T pole = pt 1 := T_pole
  have x0 : pt 0 ∈ closure half := symm_T hT0 ▸ symm_mem_closure h0τ
  have x1 : pt 1 ∈ closure half := symm_T hT1 ▸ symm_mem_closure h1τ
  have x2 : pole ∈ closure half := symm_T hT2 ▸ symm_mem_closure h2τ
  set F : Z → ℂ × ℂ → ℝ := fun z p => dist (gx (Ψ (κ z)) (mob p τ0)) (a z) +
    dist (gx (Ψ (κ z)) (mob p τ1)) (b z) + dist (gx (Ψ (κ z)) (mob p 1)) (c z) with hF
  have hFm : ∀ p, Measurable fun z => F z p := by
    intro p
    have h : ∀ w, Measurable fun z => gx (Ψ (κ z)) w := fun w =>
      (measurable_gx_const w).comp (hΨm.comp hκm)
    exact (((h _).dist ha).add ((h _).dist hb)).add ((h _).dist hc)
  have hF0 : ∀ z p, 0 ≤ F z p := fun z p => by positivity
  have hFc : ∀ z, ContinuousOn (F z) Par := by
    intro z
    have h : ∀ w : ℂ, ‖w‖ ≤ 1 → ContinuousOn (fun p => gx (Ψ (κ z)) (mob p w)) Par := by
      intro w hw
      refine (continuous_gx _).comp_continuousOn ?_
      refine ContinuousOn.div ?_ ?_ fun p hp => mob_den hp hw
      · exact (continuous_snd.mul (continuous_const.sub continuous_fst)).continuousOn
      · exact (continuous_const.sub
          ((Complex.continuous_conj.comp continuous_fst).mul continuous_const)).continuousOn
    refine (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_)
    · exact fun p hp => (h _ h0τ p hp).dist tendsto_const_nhds
    · exact fun p hp => (h _ h1τ p hp).dist tendsto_const_nhds
    · exact fun p hp => (h _ h2τ p hp).dist tendsto_const_nhds
  obtain ⟨sel, hselm, hsel⟩ := exists_select F hFm hF0 hFc
  refine ⟨fun z x => gx (Ψ (κ z)) (mob (sel z) (value (T x))), ?_, fun z hex huniq => ?_⟩
  · have hmob : Measurable fun x : Z × Sph => mob (sel x.1) (value (T x.2)) := by
      have h1 : Measurable fun x : Z × Sph => sel x.1 := hselm.comp measurable_fst
      have h2 : Measurable fun x : Z × Sph => value (T x.2) :=
        measurable_value.comp (T.continuous.measurable.comp measurable_snd)
      exact (h1.snd.mul (h2.sub h1.fst)).div (measurable_const.sub
        ((Complex.continuous_conj.measurable.comp h1.fst).mul h2))
    have hpair : Measurable fun x : Z × Sph =>
        (Ψ (κ x.1), cl (mob (sel x.1) (value (T x.2)))) :=
      (hΨm.comp (hκm.comp measurable_fst)).prodMk (continuous_cl.measurable.comp hmob)
    exact (continuous_eval (F := E)).measurable.comp hpair
  -- correctness at `z`
  obtain ⟨f, hf⟩ := hex
  have hf' := hf
  obtain ⟨⟨⟨_, hU, hbij, _, hd⟩, hcl⟩, hfa, hfb, hfc⟩ := hf'
  set ψ : E := ⟨fun x => f (T.symm (pt x.1)), hcl.comp_continuous
    (T.symm.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val))
    fun x => symm_mem_closure (mem_closedBall_zero_iff.1 x.2)⟩ with hψ
  have hψx : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → gx ψ ζ = f (T.symm (pt ζ)) := fun ζ hζ => by
    show f (T.symm (pt (cl ζ : ℂ))) = _
    rw [cl_of hζ]
  have hψi : InjOn (gx ψ) (ball 0 1) := by
    intro y hy w hw he
    rw [mem_ball_zero_iff] at hy hw
    rw [hψx y hy.le, hψx w hw.le] at he
    exact pt_injective (T.symm.injective (hbij.injOn (symm_mem_half hy) (symm_mem_half hw) he))
  have hψim : gx ψ '' ball 0 1 = region (K z) u := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rw [mem_ball_zero_iff] at hy
      rw [hψx y hy.le]
      exact hbij.mapsTo (symm_mem_half hy)
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hv
      obtain ⟨ζ, hζ, he⟩ := T_of_half hx
      exact ⟨ζ, mem_ball_zero_iff.2 hζ, by rw [hψx ζ hζ.le, symm_T he]⟩
  have hψh : Hol ψ := by
    intro ζ hζ hne
    rw [mem_ball_zero_iff] at hζ
    have h1 : ζ ≠ 1 := by
      rintro rfl
      rw [norm_one] at hζ
      exact lt_irrefl _ hζ
    have hhalf : pt (cayleyInv ζ) ∈ half := symm_pt hζ ▸ symm_mem_half hζ
    have hne' : f (pt (cayleyInv ζ)) ≠ pole := by
      rw [← symm_pt hζ, ← hψx ζ hζ.le]
      exact hne
    refine ((hd _ hhalf hne').comp ζ (differentiableAt_cayleyInv h1)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ)] with y hy
    rw [mem_ball_zero_iff] at hy
    show value (gx ψ y) = value (f (pt (cayleyInv y)))
    rw [hψx y hy.le, symm_pt hy]
  have hψs : ∀ s : ℂ, ‖s‖ = 1 → gx ψ s ∉ region (K z) u := by
    intro s hs hmem
    rw [← hψim] at hmem
    obtain ⟨y, hy, hys⟩ := hmem
    obtain ⟨r, hyr, hr1⟩ := exists_between (mem_ball_zero_iff.1 hy)
    have hV : IsOpen (gx ψ '' ball 0 r) :=
      open_image hψh hψi isOpen_ball (ball_subset_ball hr1.le)
    have hsV : gx ψ s ∈ gx ψ '' ball 0 r := ⟨y, mem_ball_zero_iff.2 hyr, hys⟩
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * s) (𝓝[<] 1) (𝓝 s) := by
      have : Tendsto (fun t : ℝ => (t : ℂ) * s) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * s)) :=
        (Complex.continuous_ofReal.mul continuous_const).tendsto _
      rw [Complex.ofReal_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := ht.eventually ((continuous_gx ψ).continuousAt.preimage_mem_nhds (hV.mem_nhds hsV))
    have h2 : ∀ᶠ t : ℝ in 𝓝[<] 1, max r 0 < t ∧ t < 1 := by
      have : max r 0 < 1 := max_lt hr1 one_pos
      exact Ioo_mem_nhdsLT this
    obtain ⟨t, ⟨w, hw, hwe⟩, htr, ht1⟩ := (h1.and h2).exists
    have ht0 : 0 ≤ t := (le_max_right r 0).trans htr.le
    have hnorm : ‖(t : ℂ) * s‖ = t := by
      rw [norm_mul, hs, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
    have := hψi (ball_subset_ball hr1.le hw) (mem_ball_zero_iff.2 (show ‖(t : ℂ) * s‖ < 1 by
      rw [hnorm]
      exact ht1)) hwe
    rw [this, mem_ball_zero_iff, hnorm] at hw
    exact absurd hw (not_lt.2 ((le_max_left r 0).trans htr.le))
  have huU : pt u ∈ region (K z) u := by
    obtain ⟨v, hv⟩ := hU.2.nonempty
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨v, hv⟩)
  obtain ⟨z0, hz0, hz0u⟩ : pt u ∈ gx ψ '' ball 0 1 := hψim.symm ▸ huU
  have hz0' : ‖z0‖ < 1 := mem_ball_zero_iff.1 hz0
  obtain ⟨s, hso, hzs, hsb, hne, hsd⟩ := local_holo hψh hψi hz0
  have hJ : chartJ (gx ψ z0) = Homeomorph.refl Sph := if_neg (hz0u ▸ pt_ne_pole u)
  rw [hJ] at hne hsd
  set δ : ℂ := deriv (fun ζ => value (gx ψ ζ)) z0 with hδ
  have hδ0 : δ ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hso hsd
    (local_inj hψi (Homeomorph.refl Sph) hsb hne) hzs
  have hδn : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hδ0)
  set p0 : ℂ × ℂ := (z0, δ / (‖δ‖ : ℂ)) with hp0
  have hp0P : p0 ∈ Par := by
    refine ⟨hz0, mem_sphere_zero_iff_norm.2 ?_⟩
    show ‖δ / (‖δ‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hδ0)]
  have hq0 := mobInv_mem hp0P
  set g0 : E := ⟨fun x => gx ψ (mob (mobInv p0) x.1), (continuous_gx ψ).comp
    (continuousOn_iff_continuous_restrict.1 (continuousOn_mob hq0))⟩ with hg0
  have hg0x : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → gx g0 ζ = gx ψ (mob (mobInv p0) ζ) := fun ζ hζ => by
    show gx ψ (mob (mobInv p0) (cl ζ : ℂ)) = _
    rw [cl_of hζ]
  have hUr : Ur u (κ z) = region (K z) u := (region_eq (hK z) u).symm
  have hg0mem : ∀ ζ : ℂ, ‖ζ‖ < 1 → gx g0 ζ ∈ region (K z) u := fun ζ hζ => by
    rw [hg0x ζ hζ.le, ← hψim]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 (norm_mob_lt hq0 hζ))
  have hGood : Good u (κ z, g0) := by
    have hg00 : gx g0 0 = pt u := by
      rw [hg0x 0 (by simp), mobInv_zero hp0P]
      exact hz0u
    have hhol : Hol g0 := by
      intro ζ hζ hne0
      have hζ' := mem_ball_zero_iff.1 hζ
      have hmz : ‖mob (mobInv p0) ζ‖ < 1 := norm_mob_lt hq0 hζ'
      have h1 := hψh _ (mem_ball_zero_iff.2 hmz) (by rwa [hg0x ζ hζ'.le] at hne0)
      refine (h1.comp ζ (differentiableAt_mob hq0 hζ'.le)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hζ] with y hy
      show value (gx g0 y) = value (gx ψ (mob (mobInv p0) y))
      rw [hg0x y (mem_ball_zero_iff.1 hy).le]
    have hder : dg g0 = ((‖δ‖ * (1 - ‖z0‖ ^ 2) : ℝ) : ℂ) := by
      have h1 : HasDerivAt (fun ζ => value (gx ψ ζ)) δ (mob (mobInv p0) 0) := by
        rw [mobInv_zero hp0P]
        exact (hψh z0 hz0 (hz0u ▸ pt_ne_pole u)).hasDerivAt
      have h2 := h1.comp (0 : ℂ) (hasDerivAt_mobInv hp0P)
      have heq : (fun ζ => value (gx g0 ζ)) =ᶠ[𝓝 0]
          (fun ζ => value (gx ψ ζ)) ∘ mob (mobInv p0) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with y hy
        show value (gx g0 y) = value (gx ψ (mob (mobInv p0) y))
        rw [hg0x y (mem_ball_zero_iff.1 hy).le]
      have h3 := h2.congr_of_eventuallyEq heq
      rw [dg_eq h3.differentiableAt, h3.deriv]
      show δ * (conj (δ / (‖δ‖ : ℂ)) * (1 - z0 * conj z0)) = _
      have e1 : δ * conj δ = (‖δ‖ : ℂ) ^ 2 := Complex.mul_conj' δ
      have e2 : z0 * conj z0 = (‖z0‖ : ℂ) ^ 2 := Complex.mul_conj' z0
      rw [map_div₀, Complex.conj_ofReal, e2]
      push_cast
      rw [div_mul_eq_mul_div, mul_div_assoc', ← mul_assoc, e1, div_eq_iff hδn]
      ring
    have hpos : 0 < ‖δ‖ * (1 - ‖z0‖ ^ 2) := by
      have : ‖z0‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz0' two_ne_zero
      exact mul_pos (norm_pos_iff.2 hδ0) (by linarith)
    refine ⟨hg00, fun n hn w hw hmem => ?_, fun j => ?_, fun j m y hy w hw hdist he => ?_, hhol,
      ?_, ?_⟩
    · have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      have hmw : ‖mob (mobInv p0) w‖ = 1 := by
        refine le_antisymm (norm_mob_le hq0 hw1.le) (not_lt.1 fun hlt => ?_)
        have := norm_mob_lt hp0P hlt
        rw [mob_inv' hp0P hw1.le, hw1] at this
        exact lt_irrefl _ this
      refine hψs _ hmw ?_
      rw [← hg0x w hw1.le, ← hUr]
      exact mem_Ur.2 ⟨n, hn, hmem⟩
    · have hsub : gx g0 '' closedBall 0 (1 - 1 / (j + 2)) ⊆
          ⋃ n : {n // Reached u (κ z) n}, B n := by
        rintro _ ⟨w, hw, rfl⟩
        have := hg0mem w ((mem_closedBall_zero_iff.1 hw).trans_lt (level_lt j))
        rw [← hUr] at this
        obtain ⟨n, hn, hwn⟩ := mem_Ur.1 this
        exact mem_iUnion.2 ⟨⟨n, hn⟩, hwn⟩
      obtain ⟨t, ht⟩ := ((isCompact_closedBall _ _).image (continuous_gx g0)).elim_finite_subcover
        (fun n : {n // Reached u (κ z) n} => B n) (fun n => B_open _) hsub
      refine ⟨t.image Subtype.val, fun n hn => ?_, fun w hw => ?_⟩
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hn
        exact m.2
      · obtain ⟨m, hm, hwm⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem _ hw))
        exact mem_iUnion₂.2 ⟨m.1, Finset.mem_image_of_mem _ hm, hwm⟩
    · have hy1 : ‖y‖ < 1 := (mem_closedBall_zero_iff.1 hy).trans_lt (level_lt j)
      have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt (level_lt j)
      rw [show gx (κ z, g0).2 y = gx g0 y from rfl, show gx (κ z, g0).2 w = gx g0 w from rfl,
        hg0x y hy1.le, hg0x w hw1.le] at he
      have h1 := hψi (mem_ball_zero_iff.2 (norm_mob_lt hq0 hy1))
        (mem_ball_zero_iff.2 (norm_mob_lt hq0 hw1)) he
      have h2 : y = w := by rw [← mob_inv' hp0P hy1.le, h1, mob_inv' hp0P hw1.le]
      rw [h2, dist_self] at hdist
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · show 0 < (dg g0).re
      rw [hder, Complex.ofReal_re]
      exact hpos
    · show (dg g0).im = 0
      rw [hder, Complex.ofReal_im]
  have hΨ0 : Ψ (κ z) = g0 := hΨ _ _ hGood
  -- the automorphism `p0` turns `g0` back into `f`
  have hback : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → gx g0 (mob p0 ζ) = f (T.symm (pt ζ)) := by
    intro ζ hζ
    rw [hg0x _ (norm_mob_le hp0P hζ), mob_inv hp0P hζ, hψx ζ hζ]
  have hfp : EqOn (fun x => gx g0 (mob p0 (value (T x)))) f (closure half) := by
    intro x hx
    obtain ⟨ζ, hζ, he⟩ := T_of_closure hx
    simp only [he, value_pt]
    rw [hback ζ hζ, symm_T he]
  have hZ : Zs F z = {p0} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨hp0P, ?_⟩, fun p hp => ?_⟩
    · have e : ∀ (x : Sph) (τ : ℂ), ‖τ‖ ≤ 1 → T x = pt τ → gx g0 (mob p0 τ) = f x :=
        fun x τ hτ he => by rw [hback τ hτ, symm_T he]
      simp only [hF, hΨ0]
      rw [e _ _ h0τ hT0, e _ _ h1τ hT1, e _ _ h2τ hT2, hfa, hfb, hfc]
      simp
    obtain ⟨hpP, hpF⟩ := hp
    simp only [hF, hΨ0] at hpF
    have n1 := dist_nonneg (x := gx g0 (mob p τ0)) (y := a z)
    have n2 := dist_nonneg (x := gx g0 (mob p τ1)) (y := b z)
    have n3 := dist_nonneg (x := gx g0 (mob p 1)) (y := c z)
    have hp1 : gx g0 (mob p τ0) = a z := dist_le_zero.1 (by linarith)
    have hp2 : gx g0 (mob p τ1) = b z := dist_le_zero.1 (by linarith)
    have hp3 : gx g0 (mob p 1) = c z := dist_le_zero.1 (by linarith)
    have hN : Normal (region (K z) u) (a z) (b z) (c z)
        (fun x => gx g0 (mob p (value (T x)))) := by
      refine ⟨hUr ▸ extended_of_good hGood (hUr.symm ▸ hU) hpP, ?_, ?_, ?_⟩
      · simp only [hT0, value_pt]
        exact hp1
      · simp only [hT1, value_pt]
        exact hp2
      · simp only [hT2, value_pt]
        exact hp3
    have heq := huniq _ _ hN hf
    refine mob_ext hpP hp0P fun ζ hζ => ?_
    have h1 := heq (subset_closure (symm_mem_half hζ))
    simp only [T.apply_symm_apply, value_pt] at h1
    rw [← hback ζ hζ.le] at h1
    exact good_inj hGood (mem_ball_zero_iff.2 (norm_mob_lt hpP hζ))
      (mem_ball_zero_iff.2 (norm_mob_lt hp0P hζ)) h1
  have hs : sel z = p0 := hsel z p0 hZ
  refine normal_congr (f := f) (fun x hx => ?_) x0 x1 x2 hf
  show gx (Ψ (κ z)) (mob (sel z) (value (T x))) = f x
  rw [hΨ0, hs]
  exact hfp hx

end IGBlueprint.Lib.N11_4BorelChart

#print axioms IGBlueprint.Lib.N11_4BorelChart.exists_borel_chart
