import IGBlueprint.Lib.N78_BdsAsm
import IGBlueprint.Lib.N78_MzcTxt

/-!
# Node 78.1, `cx_mass`, `MovingPart`: the runs of the boundary of the region

`run_cont`: where the boundary is read with a continuous time (`Reads`), each run (`RunAt`) has a continuous time. `Clear i u x`: near the angle `x` the boundary is read, and `x` does not show the
time `u` of the line `i`. `clear_fin`: all angles of a bounded interval but finitely many are clear.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzl
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Bds IGBlueprint.Lib.N78_Mzc

variable {e : Exp} {m : Curve × Curve}

/-- A run with a continuous time. -/
def RunC (e : Exp) (m : Curve × Curve) (i : Bool) (k : ℤ) (up : Bool) (u a : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo (a - ε) (a + ε)) ∧ τ a ≠ u ∧
    (∀ b ∈ Ioo (a - ε) (a + ε), τ b ∈ Ico (0 : ℝ) 1 ∧ Datum.edgeLog e m b = Datum.lineLift e m i (τ b) + (k : ℂ) * (fullTurn : ℂ) * Complex.I) ∧
    if up then StrictMonoOn τ (Ioo (a - ε) (a + ε)) else StrictAntiOn τ (Ioo (a - ε) (a + ε))

/-- Near the angle `x` a line is read; at `x` it is not the line `i` at the time `u`. -/
def Clear (e : Exp) (m : Curve × Curve) (i : Bool) (u x : ℝ) : Prop :=
  ∃ ε > 0, ∃ (j : Bool) (τ : ℝ → ℝ), ContinuousOn τ (Ioo (x - ε) (x + ε)) ∧ InjOn τ (Ioo (x - ε) (x + ε)) ∧
    (∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ (Datum.lineOf m j).run (τ y) = Datum.edge e m y) ∧ (j = i → τ x ≠ u)

theorem run_of_log (ho : Off m) (hL : Logs e m) {i : Bool} {k : ℤ} {z s : ℝ} (hz : Datum.edge e m z ≠ pole) (hs : s ∈ Ico (0 : ℝ) 1)
    (he : Datum.edgeLog e m z = Datum.lineLift e m i s + (k : ℂ) * (fullTurn : ℂ) * Complex.I) : (Datum.lineOf m i).run s = Datum.edge e m z := by
  refine eq_of_value (ho.pole i s hs) hz ?_
  rw [← exp_edgeLog hL hz, he, ← (hL.2 i).2.1 s hs, Complex.exp_add,
    show (k : ℂ) * (fullTurn : ℂ) * Complex.I = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      unfold fullTurn; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Two times which agree on a dense set, one continuous and the other monotone, agree. -/
theorem time_eq {τ σ : ℝ → ℝ} {a b : ℝ} (hτ : ContinuousOn τ (Ioo a b)) (hσ : StrictMonoOn σ (Ioo a b) ∨ StrictAntiOn σ (Ioo a b))
    (hd : ∀ c d : ℝ, a < c → c < d → d < b → ∃ z ∈ Icc c d, σ z = τ z) : ∀ z ∈ Ioo a b, σ z = τ z := by
  intro z hz
  have hat : ContinuousAt τ z := hτ.continuousAt (Ioo_mem_nhds hz.1 hz.2)
  have pick : ∀ p : ℝ → Prop, (∀ᶠ y in 𝓝 z, p y) → (∃ y ∈ Ioo a b, y < z ∧ p y ∧ σ y = τ y) ∧ ∃ y ∈ Ioo a b, z < y ∧ p y ∧ σ y = τ y := by
    intro p hp
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 hp
    set r := min δ (min (z - a) (b - z)) with hr
    have r0 : 0 < r := lt_min hδ (lt_min (by linarith [hz.1]) (by linarith [hz.2]))
    have r1 : r ≤ δ := min_le_left _ _
    have r2 : r ≤ z - a := (min_le_right _ _).trans (min_le_left _ _)
    have r3 : r ≤ b - z := (min_le_right _ _).trans (min_le_right _ _)
    constructor
    · obtain ⟨y, hy, ey⟩ := hd (z - r / 2) (z - r / 4) (by linarith) (by linarith) (by linarith)
      exact ⟨y, ⟨by linarith [hy.1], by linarith [hy.2, hz.2]⟩, by linarith [hy.2], h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]), ey⟩
    · obtain ⟨y, hy, ey⟩ := hd (z + r / 4) (z + r / 2) (by linarith [hz.1]) (by linarith) (by linarith)
      exact ⟨y, ⟨by linarith [hy.1, hz.1], by linarith [hy.2]⟩, by linarith [hy.1], h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]), ey⟩
  rcases lt_trichotomy (σ z) (τ z) with h | h | h
  · obtain ⟨⟨y, hy, hlt, h1, h2⟩, y', hy', hlt', h1', h2'⟩ := pick _ (hat.eventually_const_lt h)
    rcases hσ with q | q
    · exact absurd (q hy hz hlt) (by rw [h2]; exact h1.not_gt)
    · exact absurd (q hz hy' hlt') (by rw [h2']; exact h1'.not_gt)
  · exact h
  · obtain ⟨⟨y, hy, hlt, h1, h2⟩, y', hy', hlt', h1', h2'⟩ := pick _ (hat.eventually_lt_const h)
    rcases hσ with q | q
    · exact absurd (q hz hy' hlt') (by rw [h2']; exact h1'.not_gt)
    · exact absurd (q hy hz hlt) (by rw [h2]; exact h1.not_gt)

/-- **A run at a clear angle has a continuous time.** -/
theorem run_cont (ho : Off m) (hL : Logs e m) (hO : Once m) {i : Bool} {k : ℤ} {up : Bool} {u x : ℝ} (hc : Clear e m i u x) (h : RunAt e m i k up x) :
    RunC e m i k up u x := by
  obtain ⟨ε, hε, j, τ, hτ, hi, hr, hu⟩ := hc
  obtain ⟨ε', hε', σ, hσ, hdir⟩ := h
  set η := min ε ε' with hη
  have η0 : 0 < η := lt_min hε hε'
  have s1 : Ioo (x - η) (x + η) ⊆ Ioo (x - ε) (x + ε) := Ioo_subset_Ioo (by linarith [min_le_left ε ε']) (by linarith [min_le_left ε ε'])
  have s2 : Ioo (x - η) (x + η) ⊆ Ioo (x - ε') (x + ε') := Ioo_subset_Ioo (by linarith [min_le_right ε ε']) (by linarith [min_le_right ε ε'])
  have hne : ∀ y ∈ Ioo (x - η) (x + η), Datum.edge e m y ≠ pole := fun y hy => (hr y (s1 hy)).2 ▸ ho.pole j _ (hr y (s1 hy)).1
  have get : ∀ c d : ℝ, x - η < c → c < d → d < x + η → ∃ z ∈ Icc c d, i = j ∧ σ z = τ z := by
    intro c d h1 h2 h3
    have hs : Icc c d ⊆ Ioo (x - η) (x + η) := fun z hz => ⟨h1.trans_le hz.1, hz.2.trans_lt h3⟩
    obtain ⟨z, hz, g1, g2⟩ := good_angle hO (j := j) h2 (hτ.mono (hs.trans s1)) (hi.mono (hs.trans s1)) fun z hz => (hr z (s1 (hs hz))).1
    have hz' := hs hz
    have he := run_of_log ho hL (hne z hz') (hσ z (s2 hz')).1 (hσ z (s2 hz')).2
    have h0 := (hσ z (s2 hz')).1
    rw [← (hr z (s1 hz')).2] at he
    refine ⟨z, hz, ?_⟩
    by_cases hij : i = j
    · subst hij
      have h5 : σ z ∈ (Datum.lineOf m i).times ((Datum.lineOf m i).run (τ z)) := ⟨⟨h0.1, h0.2.le⟩, he⟩
      rw [g1] at h5
      exact ⟨rfl, h5⟩
    · have h6 : i = !j := by cases i <;> cases j <;> first | rfl | exact absurd rfl hij
      subst h6
      exact absurd ⟨σ z, ⟨h0.1, h0.2.le⟩, he⟩ g2
  obtain ⟨-, -, hij, -⟩ := get (x - η / 2) (x + η / 2) (by linarith) (by linarith) (by linarith)
  have hd' : StrictMonoOn σ (Ioo (x - η) (x + η)) ∨ StrictAntiOn σ (Ioo (x - η) (x + η)) := by
    cases up
    · exact Or.inr (StrictAntiOn.mono hdir s2)
    · exact Or.inl (StrictMonoOn.mono hdir s2)
  have heq := time_eq (hτ.mono s1) hd' fun c d h1 h2 h3 => by
    obtain ⟨z, hz, -, h⟩ := get c d h1 h2 h3; exact ⟨z, hz, h⟩
  refine ⟨η, η0, σ, (hτ.mono s1).congr heq, ?_, fun b hb => hσ b (s2 hb), ?_⟩
  · rw [heq x ⟨by linarith, by linarith⟩]; exact hu hij.symm
  · cases up
    · exact StrictAntiOn.mono hdir s2
    · exact StrictMonoOn.mono hdir s2

/-- On an interval where a line is read all points but one at most are clear. -/
theorem clear_run {i : Bool} {u a b : ℝ} (h : Reads e m (Ioo a b)) : ∃ v : ℝ, ∀ x ∈ Ioo a b, x ≠ v → Clear e m i u x := by
  obtain ⟨j, τ, hτ, hd, hr⟩ := h
  have hi : InjOn τ (Ioo a b) := hd.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have key : ∀ x ∈ Ioo a b, (j = i → τ x ≠ u) → Clear e m i u x := by
    intro x hx hn
    set ε := min (x - a) (b - x) with hε
    have hs : Ioo (x - ε) (x + ε) ⊆ Ioo a b :=
      Ioo_subset_Ioo (by linarith [min_le_left (x - a) (b - x)]) (by linarith [min_le_right (x - a) (b - x)])
    exact ⟨ε, lt_min (by linarith [hx.1]) (by linarith [hx.2]), j, τ, hτ.mono hs, hi.mono hs, fun y hy => hr y (hs hy), hn⟩
  by_cases hv : ∃ v ∈ Ioo a b, τ v = u
  · obtain ⟨v, hv, ev⟩ := hv
    exact ⟨v, fun x hx hne => key x hx fun _ he => hne (hi hx hv (he.trans ev.symm))⟩
  · exact ⟨0, fun x hx _ => key x hx fun _ he => hv ⟨x, hx, he⟩⟩

/-- **All angles but finitely many are clear.** -/
theorem clear_fin (hS : ∀ x, SideReads e m x) (i : Bool) (u a b : ℝ) : {x ∈ Icc a b | ¬ Clear e m i u x}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc fun x hx => hx.1
  obtain ⟨ε, hε, h1, h2⟩ := hS x
  obtain ⟨v, hv⟩ := clear_run (i := i) (u := u) h1
  obtain ⟨w, hw⟩ := clear_run (i := i) (u := u) h2
  have hnear : ∀ᶠ y in 𝓝[≠] x, Clear e m i u y := by
    have g0 : ∀ᶠ y in 𝓝[≠] x, y ∈ Ioo (x - ε) (x + ε) := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    have g : ∀ v : ℝ, ∀ᶠ y in 𝓝[≠] x, y ≠ v := fun v => by
      by_cases hv : v = x
      · subst hv; exact eventually_mem_nhdsWithin
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Ne.symm hv))
    filter_upwards [g0, g v, g w, eventually_mem_nhdsWithin] with y k0 k1 k2 k3
    rcases lt_or_gt_of_ne k3 with h | h
    · exact hv y ⟨k0.1, h⟩ k1
    · exact hw y ⟨h, k0.2⟩ k2
  rw [accPt_iff_frequently_nhdsNE] at hx
  exact hx (hnear.mono fun y hy h => h.2 hy)

end IGBlueprint.Lib.N78_Mzl
