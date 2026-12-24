import IGBlueprint.Lib.N34_4CompMeas
import IGBlueprint.Lib.N25_4FinScale

/-!
# `CarryStep`: the component of a window in a disk

`cmp q r q₀ W` is the component of `W ∩ B(q,r)` at `q₀`. It is a Borel function of `W`. `Cir q r r' q₀ ρ` is the Borel set of windows `W`
for which no circle of radius `< ρ` in `W` surrounds a frontier point of this component in `B(q,r')`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace

namespace IGBlueprint.Lib.N79_1Rul.Cry

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_4Fin IGBlueprint.Lib.N34_4

/-- The component at `q₀` of the part of the window in the disk. -/
def cmp (q : ℂ) (r : ℝ) (q₀ : ℂ) (W : Window) : Window := compAt q₀ (W ⊓ bW q r)

variable {q q₀ : ℂ} {r r' ρ : ℝ} {W W' : Window}

theorem points_cmp : points (cmp q r q₀ W) = connectedComponentIn (points W ∩ ball q r) q₀ := points_compAt _ _

theorem cmp_sub : points (cmp q r q₀ W) ⊆ points W ∩ ball q r := by rw [points_cmp]; exact connectedComponentIn_subset _ _

theorem cmp_le : cmp q r q₀ W ≤ W := fun _ h => (cmp_sub h).1

theorem measurable_cmp (q : ℂ) (r : ℝ) (q₀ : ℂ) : Measurable (cmp q r q₀) := by
  refine (comp_meas q₀).1.comp (measurable_window_of_subset _ fun O hO => ?_)
  exact measurableSet_open_subset hO _ fun K hK => measurableSet_sub_inf hK _

/-- The component is closed in the part of the window in the disk. -/
theorem cmp_closed {a : ℂ} (ha : a ∈ points W) (ha' : a ∈ ball q r) (hc : a ∈ closure (points (cmp q r q₀ W))) :
    a ∈ points (cmp q r q₀ W) := by
  rw [points_cmp] at hc ⊢
  have ho : IsOpen (points W ∩ ball q r) := W.isOpen.inter isOpen_ball
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hc _ ho.connectedComponentIn (mem_connectedComponentIn ⟨ha, ha'⟩)
  rw [connectedComponentIn_eq hx', ← connectedComponentIn_eq hx]
  exact mem_connectedComponentIn ⟨ha, ha'⟩

/-! ### Circles around frontier points -/

/-- No circle of radius `< ρ` in `W` surrounds a frontier point of the component in the smaller disk. The surrounded part of the disk is
convex, so it contains a frontier point when it meets the component and is not inside it. -/
def Cir (q : ℂ) (r r' : ℝ) (q₀ : ℂ) (ρ : ℝ) : Set Window :=
  {W | ∀ (n : ℕ) (s : ℚ), (s : ℝ) < ρ → sphere (denseSeq ℂ n) s ⊆ points W →
    (∃ k : ℕ, denseSeq ℂ k ∈ ball (denseSeq ℂ n) s ∩ ball q r' ∧ denseSeq ℂ k ∈ points (cmp q r q₀ W)) →
      ball (denseSeq ℂ n) s ∩ ball q r' ⊆ points (cmp q r q₀ W)}

theorem measurableSet_open_sub {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {V : Window | O ⊆ points V} := by
  exact measurableSet_open_subset hO _ fun K hK => N2_3.measurableSet_subset_window hK

theorem measurableSet_Cir (q : ℂ) (r r' : ℝ) (q₀ : ℂ) (ρ : ℝ) : MeasurableSet (Cir q r r' q₀ ρ) := by
  unfold Cir
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
  refine MeasurableSet.imp (N2_3.measurableSet_subset_window (isCompact_sphere _ _)) (MeasurableSet.imp ?_ ?_)
  · simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter ?_
    have h1 := measurable_cmp q r q₀ (N2_3.measurableSet_subset_window (isCompact_singleton (x := denseSeq ℂ k)))
    simp only [preimage_ofPred_eq, singleton_subset_iff] at h1
    exact h1
  · exact measurable_cmp q r q₀ (measurableSet_open_sub (isOpen_ball.inter isOpen_ball))

/-- **Small circles about frontier points leave the window.** -/
theorem circle_out (h : W ∈ Cir q r r' q₀ ρ) {a : ℂ} (ha : a ∈ ball q r') (hc : a ∈ closure (points (cmp q r q₀ W)))
    (hn : a ∉ points (cmp q r q₀ W)) {s : ℝ} (hs : s ∈ Ioo 0 ρ) : ∃ z, ‖z - a‖ = s ∧ z ∉ W := by
  by_contra hcon
  push Not at hcon
  have h1 : sphere a s ⊆ points W := fun z hz => hcon z (by rwa [← dist_eq_norm])
  obtain ⟨δ, hδ, h2⟩ := (isCompact_sphere a s).exists_thickening_subset_open W.isOpen h1
  set e := min (min (δ / 4) (s / 4)) ((ρ - s) / 2) with he
  have he0 : 0 < e := lt_min (lt_min (by linarith) (by linarith [hs.1])) (by linarith [hs.2])
  have e1 : e ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e ≤ s / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : e ≤ (ρ - s) / 2 := min_le_right _ _
  obtain ⟨n, hn1⟩ := (denseRange_denseSeq ℂ).exists_dist_lt a he0
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show s < s + e by linarith)
  set a' := denseSeq ℂ n
  have h3 : sphere a' (t : ℝ) ⊆ points W := fun z hz => by
    refine h2 (mem_thickening_iff.2 ?_)
    rw [mem_sphere] at hz
    have h5 := dist_triangle z a' a
    have h6 := dist_triangle z a a'
    rw [dist_comm a' a] at h5
    have h7 : 0 < dist z a := by linarith [hs.1]
    -- the radial projection to the circle
    have h8 : ‖z - a‖ = dist z a := (dist_eq_norm z a).symm
    refine ⟨a + ((s / dist z a : ℝ) : ℂ) * (z - a), ?_, ?_⟩
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, h8, Real.norm_of_nonneg (by have := hs.1; positivity)]
      field_simp
    · have h9 : z - (a + ((s / dist z a : ℝ) : ℂ) * (z - a)) = ((1 - s / dist z a : ℝ) : ℂ) * (z - a) := by push_cast; ring
      rw [dist_eq_norm, h9, norm_mul, Complex.norm_real, h8, Real.norm_eq_abs]
      have h10 : |1 - s / dist z a| * dist z a = |dist z a - s| := by
        rw [← abs_of_pos h7, ← abs_mul, abs_of_pos h7]; congr 1; field_simp
      rw [h10, abs_lt]; constructor <;> linarith
  have h4 : a ∈ ball a' (t : ℝ) ∩ ball q r' := ⟨by rw [mem_ball]; linarith, ha⟩
  have ho : IsOpen (ball a' (t : ℝ) ∩ ball q r') := isOpen_ball.inter isOpen_ball
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hc _ ho h4
  obtain ⟨k, hk⟩ := (denseRange_denseSeq ℂ).exists_mem_open (ho.inter (cmp q r q₀ W).isOpen) ⟨x, hx, hx'⟩
  exact hn (h n t (by linarith) h3 ⟨k, hk.1, hk.2⟩ h4)

/-- The criterion: the frontier points lie on connected sets outside the window which leave the circles. -/
theorem mem_Cir (hr : r' ≤ r) (h : ∀ a ∈ ball q r', a ∉ points W → a ∈ closure (points (cmp q r q₀ W)) → ∃ Λ : Set ℂ, IsPreconnected Λ ∧
      a ∈ Λ ∧ Disjoint Λ (points W) ∧ ∀ (c : ℂ) (s : ℝ), s < ρ → ¬ Λ ⊆ ball c s) : W ∈ Cir q r r' q₀ ρ := by
  rintro n s hs h1 ⟨k, hk1, hk2⟩
  have hcv : IsPreconnected (ball (denseSeq ℂ n) (s : ℝ) ∩ ball q r') := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  refine hcv.subset_of_closure_inter_subset (cmp q r q₀ W).isOpen ⟨_, hk1, hk2⟩ ?_
  rintro a ⟨ha2, ha⟩
  by_contra ha1
  have ha3 : a ∉ points W := fun h2 => ha1 (cmp_closed h2 (ball_subset_ball hr ha.2) ha2)
  obtain ⟨Λ, hΛ, haΛ, hd, hbig⟩ := h a ha.2 ha3 ha2
  obtain ⟨b, hb, hbn⟩ := not_subset.1 (hbig (denseSeq ℂ n) s hs)
  obtain ⟨z, hz, hzs⟩ := hΛ.intermediate_value haΛ hb (f := fun z => dist z (denseSeq ℂ n)) (by fun_prop)
    (show (s : ℝ) ∈ Icc _ _ from ⟨(mem_ball.1 ha.1).le, not_lt.1 hbn⟩)
  exact disjoint_left.1 hd hz (h1 hzs)

/-- Equality of two measurable windows is an event. -/
theorem measurableSet_eq {Ω : Type} [MeasurableSpace Ω] {A B : Ω → Window} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {x | A x = B x} := by
  have e : {x | A x = B x} = ⋂ s : Finset ℕ, {x | N2_3.kSet s ⊆ points (A x) ↔ N2_3.kSet s ⊆ points (B x)} := by
    ext x
    simp only [mem_iInter]
    refine ⟨fun h s => by show _ ↔ _; rw [show A x = B x from h], fun h => ?_⟩
    have key : ∀ V V' : Window, (∀ s, N2_3.kSet s ⊆ points V → N2_3.kSet s ⊆ points V') → V ≤ V' := fun V V' hs z hz => by
      obtain ⟨n, hn⟩ := N2_3.exists_sn (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
      exact hs _ (N2_3.kSet_sn_subset V n) (N2_3.oSet_subset_kSet _ (hn rfl))
    exact le_antisymm (key _ _ fun s hs => (h s).1 hs) (key _ _ fun s hs => (h s).2 hs)
  rw [e]
  refine MeasurableSet.iInter fun s => ?_
  have h1 := hA (N2_3.measurableSet_subset_window (N2_3.isCompact_kSet s))
  have h2 := hB (N2_3.measurableSet_subset_window (N2_3.isCompact_kSet s))
  exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 h1).iff (measurableSet_setOfPred.1 h2))

end IGBlueprint.Lib.N79_1Rul.Cry
