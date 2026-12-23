import IGBlueprint.Lib.N72_6FinCelTrk
import IGBlueprint.Lib.N66_1FinCelRun
import IGBlueprint.Lib.N66_1FinCelCar

/-!
# Node 72.6, the cells: the rule of a walk at the real line

`WRule k b s R o`: the walk `R` in the data `b` at the time `o`. If `R` runs along the real line around `o`, it moves away from its root on one side `σ`, and there the
reading of the data is at most `-2`; if it leaves the line at `o`, the point is a change of the data. `rule_of_front`: the walks of the candidates have this rule.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean clean_value Meet Ahead Near LineAt LandsAt)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N65_4Fin (Front spot_of_track turn_none)
open IGBlueprint.Lib.N66_1Fin (RealOn Leaves turn_in turn_end near_at spot_line)
open IGBlueprint.Lib.N67_1Fin (RealTurn)

/-- The path is on the real line at the times near `o`. -/
def Rn (R : ℝ → Sph) (o : ℝ) : Prop := ∀ᶠ u in 𝓝 o, R u ∈ range realPt

/-- The path comes to the point `y` along the line in the direction `σ`. -/
def Dir (R : ℝ → Sph) (o : ℝ) (σ : Side) (y : ℝ) : Prop := ∀ᶠ u in 𝓝[<] o, ∀ x : ℝ, R u = realPt x → 0 < σ.sign * (y - x)

/-- The path is on the line just before `o`, and not just after `o`. -/
def Ends (R : ℝ → Sph) (o : ℝ) : Prop := (∀ᶠ u in 𝓝[<] o, R u ∈ range realPt) ∧ ¬ ∀ᶠ u in 𝓝[>] o, R u ∈ range realPt

/-- **The rule of a walk at the real line.** -/
structure WRule (k : ℝ) (b : Steps) (s : Side) (R : ℝ → Sph) (o : ℝ) : Prop where
  inside : Rn R o → ∀ y : ℝ, R o = realPt y → ∃ σ : Side, Dir R o σ y ∧ (y ∉ b.changes → b.reading k s.θ σ y ≤ -2)
  ends : Ends R o → ∀ y : ℝ, R o = realPt y → y ∈ b.changes

theorem Rn.both {R : Curve} {o : ℝ} (h : Rn R.run o) : ∃ δ > 0, RealOn R (o - δ) o ∧ RealOn R o (o + δ) := by
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 h
  rw [Real.ball_eq_Ioo] at h1
  exact ⟨δ, hδ, fun r hr => h1 ⟨hr.1, by linarith [hr.2]⟩, fun r hr => h1 ⟨by linarith [hr.1], hr.2⟩⟩

/-! ### A change of the clock -/

/-- `κ` is an increasing change of the clock near `o`. -/
structure Ck (κ : ℝ → ℝ) (o : ℝ) : Prop where
  all : map κ (𝓝 o) = 𝓝 (κ o)
  lt : map κ (𝓝[<] o) = 𝓝[<] (κ o)
  gt : map κ (𝓝[>] o) = 𝓝[>] (κ o)

theorem ck_of {κ : ℝ → ℝ} {c d o : ℝ} (hc : ContinuousOn κ (Icc c d)) (hm : StrictMonoOn κ (Icc c d)) (ho : o ∈ Ioo c d) : Ck κ o := by
  have hoI : o ∈ Icc c d := Ioo_subset_Icc_self ho
  have hco : ContinuousAt κ o := hc.continuousAt (Icc_mem_nhds ho.1 ho.2)
  have hl : map κ (𝓝[<] o) = 𝓝[<] (κ o) := by
    refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨hco.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩) fun S hS => ?_
    · filter_upwards [Ioo_mem_nhdsLT ho.1] with u hu using hm ⟨hu.1.le, hu.2.le.trans ho.2.le⟩ hoI hu.2
    · obtain ⟨a, ha, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem (mem_map.1 hS) (Ioo_mem_nhdsLT ho.1))
      have ha' : max a c ∈ Icc c d := ⟨le_max_right _ _, (max_lt ha ho.1).le.trans ho.2.le⟩
      have h2 : max a c < o := max_lt ha ho.1
      refine mem_of_superset (Ioo_mem_nhdsLT (hm ha' hoI h2)) fun v hv => ?_
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo h2.le (hc.mono (Icc_subset_Icc ha'.1 hoI.2)) hv
      exact (h1 ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩).1
  have hg : map κ (𝓝[>] o) = 𝓝[>] (κ o) := by
    refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨hco.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩) fun S hS => ?_
    · filter_upwards [Ioo_mem_nhdsGT ho.2] with u hu using hm hoI ⟨ho.1.le.trans hu.1.le, hu.2.le⟩ hu.1
    · obtain ⟨a, ha, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (mem_map.1 hS)
      have h2 : o < min a d := lt_min ha ho.2
      have ha' : min a d ∈ Icc c d := ⟨ho.1.le.trans h2.le, min_le_right _ _⟩
      refine mem_of_superset (Ioo_mem_nhdsGT (hm hoI ha' h2)) fun v hv => ?_
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo h2.le (hc.mono (Icc_subset_Icc hoI.1 ha'.2)) hv
      exact h1 ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  refine ⟨?_, hl, hg⟩
  rw [← nhdsNE_sup_pure, ← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, ← nhdsLT_sup_nhdsGT, map_sup, map_sup, hl, hg, map_pure]

variable {κ : ℝ → ℝ} {o : ℝ} {T : ℝ → Sph}

theorem Ck.rn (h : Ck κ o) : Rn (T ∘ κ) o ↔ Rn T (κ o) := by unfold Rn; rw [← h.all, eventually_map]; rfl
theorem Ck.dir (h : Ck κ o) {σ : Side} {y : ℝ} : Dir (T ∘ κ) o σ y ↔ Dir T (κ o) σ y := by unfold Dir; rw [← h.lt, eventually_map]; rfl
theorem Ck.ends (h : Ck κ o) : Ends (T ∘ κ) o ↔ Ends T (κ o) := by unfold Ends; rw [← h.lt, ← h.gt, eventually_map, eventually_map]; rfl

theorem rn_congr {R : ℝ → Sph} (h : T =ᶠ[𝓝 o] R) : Rn T o ↔ Rn R o := eventually_congr (h.mono fun u hu => by rw [hu])
theorem dir_congr {R : ℝ → Sph} (h : T =ᶠ[𝓝 o] R) {σ : Side} {y : ℝ} : Dir T o σ y ↔ Dir R o σ y :=
  eventually_congr ((h.filter_mono nhdsWithin_le_nhds).mono fun u hu => by rw [hu])
theorem ends_congr {R : ℝ → Sph} (h : T =ᶠ[𝓝 o] R) : Ends T o ↔ Ends R o :=
  and_congr (eventually_congr ((h.filter_mono nhdsWithin_le_nhds).mono fun u hu => by rw [hu]))
    (not_congr (eventually_congr ((h.filter_mono nhdsWithin_le_nhds).mono fun u hu => by rw [hu])))

/-! ### The walks of the candidates -/

variable {C : Set Sample} {K r : ℝ} {b : Steps} {g : HField} {S A : Curve} {s : Side}

/-- A walk is a piece of itself. -/
theorem turn_self {t y : ℝ} (h : Front C (dual K) s.θ (clean b) (shift (centeredOut (dual K) g) (s.θ * chi (dual K))) r S A)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hy : A.run t = realPt y) {σ : Side} (hσ : 0 < σ.sign * (y - r)) : RealTurn C K (clean b) s g A t y 0 σ := by
  refine ⟨r, S, A, t, ⟨0, ⟨le_rfl, ht.1⟩, 0, ⟨le_rfl, ht.1⟩, rfl⟩, ⟨1, ⟨ht.2, le_rfl⟩, 1, ⟨ht.2, le_rfl⟩, rfl⟩, ?_, fun h0 => absurd rfl h0, fun _ => ?_⟩
  · rw [turn_none]; exact spot_of_track h ht hy hσ
  · rw [turn_none]; exact h.2 t ht y hy σ hσ

/-- **The rule of the walk of a candidate.** -/
theorem rule_of_front (hK : 4 < K) (hC : Leaves C) (hb : b.valid) (h : Front C (dual K) s.θ (clean b) (shift (centeredOut (dual K) g) (s.θ * chi (dual K))) r S A)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : WRule (dual K) b s A.run t := by
  have hlen : 0 < N1_1.Lc A := N67_1Fin.len_simple h.1.simple
  have hside : ∀ {t y : ℝ}, t ∈ Ioo (0 : ℝ) 1 → A.run t = realPt y → ∃ σ : Side, 0 < σ.sign * (y - r) := fun ht hy =>
    N9_3Fin.sign_pos_or (sub_ne_zero.2 fun e => h.1.root _ ht (e ▸ hy))
  have hin : ∀ {t y : ℝ} {σ : Side}, t ∈ Ioo (0 : ℝ) 1 → Rn A.run t → A.run t = realPt y → 0 < σ.sign * (y - r) →
      Dir A.run t σ y ∧ (y ∉ b.changes → b.reading (dual K) s.θ σ y ≤ -2) := by
    intro t y σ ht hr hy hσ
    obtain ⟨δ, hδ, h1, h2⟩ := hr.both
    obtain ⟨-, h3⟩ := turn_in hC (turn_self h ht hy hσ) hlen ht hy (by linarith) h1 (by linarith) h2
    constructor
    · obtain ⟨a, ha, h4⟩ := spot_line (spot_of_track h ht hy hσ) (by linarith) h1
      refine mem_of_superset (Ioo_mem_nhdsLT ha.2) fun u hu x hx => ?_
      obtain ⟨x', h5, h6⟩ := h4 u hu
      have h7 : x = x' := by
        have := OnePoint.coe_injective (hx.symm.trans h5); exact_mod_cast this
      rw [h7]; exact h6 σ hσ
    · intro hn
      have hcl : ∀ᶠ x in 𝓝 y, x ∉ b.changes := (Finset.finite_toSet b.changes).isClosed.isOpen_compl.mem_nhds hn
      obtain ⟨x, h5, ⟨h6, h7⟩, -⟩ := near_at h3 ((hb y hn).and hcl)
      unfold Steps.reading at h5 ⊢
      rwa [clean_value hb h7, h6] at h5
  refine ⟨fun hr y hy => ?_, fun he y hy => ?_⟩
  · obtain ⟨σ, hσ⟩ := hside ht hy
    exact ⟨σ, hin ht hr hy hσ⟩
  · obtain ⟨σ, hσ⟩ := hside ht hy
    obtain ⟨he1, hn⟩ := he
    obtain ⟨a, ha, hr⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 he1
    replace hr : RealOn A a t := fun r hr' => hr hr'
    obtain ⟨-, h3⟩ := turn_end (turn_self h ht hy hσ) hlen ht hy ha hr fun a' ha' hR => hn (mem_of_superset (Ioo_mem_nhdsGT ha') hR)
    by_contra hyc
    have hcl : ∀ᶠ x in 𝓝 y, x ∉ b.changes := (Finset.finite_toSet b.changes).isClosed.isOpen_compl.mem_nhds hyc
    obtain ⟨x, h5, ⟨h6, h7⟩, -⟩ := near_at h3 ((hb y hyc).and hcl)
    have hpos : ∀ᶠ x in 𝓝 y, 0 < σ.sign * (x - r) :=
      (isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))).mem_nhds hσ
    have hq := (N59_1Fin.re_cont A hy)
    obtain ⟨u, ⟨h8, h9, h10⟩, hu, hu0⟩ := (((hq.mono_left nhdsWithin_le_nhds).eventually ((hb y hyc).and (hcl.and hpos))).and
      ((show ∀ᶠ u in 𝓝[<] t, u ∈ Ioo a t from Ioo_mem_nhdsLT ha).and (show ∀ᶠ u in 𝓝[<] t, 0 < u from mem_of_superset (Ioo_mem_nhdsLT ht.1) Ioo_subset_Ioi_self))).exists
    obtain ⟨y', h11⟩ := hr u hu
    rw [← h11, show (value (realPt y')).re = y' from Complex.ofReal_re y'] at h8 h9 h10
    have h12 := (hin ⟨hu0, hu.2.trans ht.2⟩ (by filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr' using hr r hr') h11.symm h10).2 h9
    unfold Steps.reading at h5 h12
    rw [clean_value hb h7, h6] at h5
    rw [h8] at h12
    exact absurd h5 (not_lt.2 h12)

end IGBlueprint.Lib.N72_6Fin.Cel
