import IGBlueprint.Lib.N7_3FinTurnB
import IGBlueprint.Lib.N8_1FinLaw
import IGBlueprint.Lib.N42_1FinSampler

/-!
# Node 7.3: the two passes

`base k s u`: the two passes along a valid wall are regular and fresh, with no hypothesis (the part of
node 7.3 used in Sections 8 and 9). `two_good`: both passes are good, and nothing remains of the wall
after the second one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin (Rec)

/-! ### The flipped wall is measurable -/

theorem measurable_reverse {Ω : Type} [MeasurableSpace Ω] {l : Ω → Marks} (hl : Measurable l) :
    Measurable fun ω => (l ω).reverse := by
  refine measurable_marks_of (by simpa using measurable_len hl) fun i => ?_
  have e : (fun ω => (l ω).reverse.getD i (0, 0)) = fun ω =>
      if i < (l ω).length then (l ω).getD ((l ω).length - 1 - i) (0, 0) else (0, 0) := by
    funext ω
    by_cases h : i < (l ω).length
    · rw [ite_eq_left h, List.getD_eq_getElem _ _ (by simpa using h),
        List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]
    · rw [ite_eq_right h, List.getD_eq_default _ _ (by simpa using h)]
  rw [e]
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_len hl)) ?_ measurable_const
  have h1 : Measurable fun p : ℕ × Ω => (l p.2).getD (p.1 - 1 - i) (0, 0) :=
    measurable_from_prod_countable_right fun n => measurable_get hl (n - 1 - i)
  exact h1.comp ((measurable_len hl).prodMk measurable_id)

/-- The flipped wall, in closed form. -/
def flM (v : Wall) : Wall :=
  ⟨-(v.bottom + (v.steps.map fun m => m.2).sum), v.steps.reverse.map fun x => ((x.1)⁻¹, x.2)⟩

theorem measurable_flM : Measurable flM := by
  refine measurable_wall ((measurable_bottom.add (measurable_sum measurable_steps
    (measurable_snd.comp measurable_snd))).neg) ?_
  exact measurable_map (measurable_reverse measurable_steps) (g := fun p => ((p.2.1)⁻¹, p.2.2))
    (((measurable_fst.comp measurable_snd).inv).prodMk (measurable_snd.comp measurable_snd))

theorem flM_eq {v : Wall} (hv : v.valid) : flM v = v.flip := by
  rw [N8_1Fin.flip_eq hv]
  unfold flM
  congr 2
  show _ = v.bottom + ∑ i, v.diff i
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [Wall.diff]

/-! ### Two passes with random data -/

section Two

variable {Ω 𝒴 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒴] {P : Measure Ω} [IsFiniteMeasure P]
  {k : ℝ} {s : Side} {Y : Ω → 𝒴} {U : Ω → Wall} {H : Ω → HField}

theorem ae_good (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) : ∀ᵐ ω ∂P, (pas k s U H ω).good := by
  filter_upwards [hU, ae_regular' hk hU hC] with ω h3 h4
  obtain ⟨n, h5, h6⟩ := exists_end (p := pas k s U H ω) hk h3 h4
  exact (end_at (p := pas k s U H ω) hk h3 h4 h5 h6).1

/-- **The data of the second pass.** -/
theorem second (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) :
    CL P (fun ω => ((pas k s U H ω).endHistory, (pas k s U H ω).remaining.flip))
      (fun ω => (pas k s U H ω).turnedField) (kap0 (ℕ → Rec) k s.opp) := by
  have hrem : ∀ᵐ ω ∂P, (pas k s U H ω).remaining.valid :=
    (ae_good hk hU hC).mono fun ω h => h.2.2.2.2.2.2.1.1
  have h1 := pass_noise hk hU hC
  let K1 : Kernel (Fin' 𝒴) HField := (WK k).comap (fun z => passWord k s.opp (flM z.2))
    ((measurable_passWord k s.opp).comp (measurable_flM.comp measurable_snd))
  have h2 := h1.output (K' := K1) (T := fun p => trn (ang k s) p.2)
    ((measurable_trn (cont_ang k s)).comp measurable_snd) (hrem.mono fun ω h => by
      show (WK k (passWord k s (pas k s U H ω).remaining)).map (trn (ang k s)) =
        WK k (passWord k s.opp (flM (pas k s U H ω).remaining))
      rw [flM_eq h]
      exact turn_law hk h)
  have h3 := h2.coarsen (K' := kap0 (ℕ → Rec) k s.opp) (g := fun z => (z.1.2, flM z.2))
    ((measurable_snd.comp measurable_fst).prodMk (measurable_flM.comp measurable_snd))
    (Eventually.of_forall fun ω => rfl)
  exact h3.congr (hrem.mono fun ω h => Prod.ext rfl (flM_eq h)) (Eventually.of_forall fun ω => rfl)

theorem flip_nonneg {v : Wall} (hv : v.valid) (hn : ∀ x, 0 ≤ x → v.val x ≤ 0) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ v.flip.val x := by
  refine val_of_ae (p := fun y => 0 ≤ y) ?_ hx
  have h1 : ((fun r : ℝ => r⁻¹) ⁻¹' {y | ∃ m ∈ v.steps, m.1 = |y|}).Finite :=
    (finite_steps v).preimage inv_injective.injOn
  filter_upwards [ae_restrict_of_ae (h1.countable.ae_notMem volume), ae_restrict_mem measurableSet_Ioi]
    with r h2 h3
  have h3 : 0 < r := h3
  rw [flip_val' hv h3 fun m hm e => h2 ⟨m, hm, by rw [e, abs_of_pos (inv_pos.2 h3)]⟩]
  exact neg_nonneg.2 (hn _ (inv_pos.2 h3).le)

/-- After a pass along a nonnegative wall nothing remains. -/
theorem rem_zero {p : Pass} (hg : p.good) (h0 : ∀ x, 0 ≤ x → 0 ≤ p.data.val x) {x : ℝ} (hx : 0 ≤ x) :
    p.remaining.val x = 0 := by
  refine le_antisymm (hg.2.2.2.2.2.2.2 x hx) ?_
  refine val_of_ae (p := fun y => 0 ≤ y) ?_ hx
  filter_upwards [hg.2.2.2.2.2.2.1.2.2] with r hr
  rw [hr]
  unfold Pass.exposed
  split_ifs
  · exact h0 _ (abs_nonneg _)
  · exact le_rfl

end Two

/-! ### The passes along a fixed wall -/

variable {k : ℝ} {s : Side} {u : Wall}

theorem first (hk : ordinary k) (hu : u.valid) :
    CL ((passWord k s u).field k) (fun h => ((), u)) id (kap0 Unit k s) := by
  have hp : IsProbabilityMeasure ((passWord k s u).field k) := N7_1F.isProb_word k _
  refine ⟨aemeasurable_const, aemeasurable_id, fun f hf => ?_⟩
  have e : kap0 Unit k s ((), u) = (passWord k s u).field k := WK_eq hk (passWord_ordered hu)
  rw [e, lintegral_const, measure_univ, mul_one]
  rfl

/-- The first pass, as a pass with random data. -/
theorem up_eq : upPass k s u = pas k s (fun _ => u) id := rfl

/-- The second pass, as a pass with random data. -/
theorem down_eq {Ω : Type} (U : Ω → Wall) (H : Ω → HField) (ω : Ω) : (pas k s U H ω).down =
    pas k s.opp (fun ω => (pas k s U H ω).remaining.flip) (fun ω => (pas k s U H ω).turnedField) ω := rfl

section Two

variable {Ω 𝒴 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒴] {P : Measure Ω} [IsFiniteMeasure P]
  {Y : Ω → 𝒴} {U : Ω → Wall} {H : Ω → HField}

theorem ae_flip_valid (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) :
    ∀ᵐ ω ∂P, (pas k s U H ω).remaining.flip.valid :=
  (ae_good hk hU hC).mono fun _ hg => N8_1Fin.flip_valid hg.2.2.2.2.2.2.1.1

theorem ae_two (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) :
    ∀ᵐ ω ∂P, (pas k s U H ω).good ∧ (pas k s U H ω).down.good ∧
      ∀ x : ℝ, 0 ≤ x → (pas k s U H ω).down.remaining.val x = 0 := by
  have h4 := ae_good hk (ae_flip_valid hk hU hC) (second hk hU hC)
  filter_upwards [ae_good hk hU hC, h4] with ω g1 g2
  rw [← down_eq] at g2
  refine ⟨g1, g2, fun x hx => rem_zero g2 (fun y hy => ?_) hx⟩
  exact flip_nonneg g1.2.2.2.2.2.2.1.1 g1.2.2.2.2.2.2.2 hy

theorem fresh_two (hk : ordinary k) (hU : ∀ᵐ ω ∂P, (U ω).valid)
    (hC : CL P (fun ω => (Y ω, U ω)) H (kap0 𝒴 k s)) :
    Pass.fresh P k (fun ω => (pas k s U H ω).endHistory) (fun ω => (pas k s U H ω).down) := by
  have h1 := pass_fresh hk (ae_flip_valid hk hU hC) (second hk hU hC)
  simp only [down_eq]
  exact h1

end Two

theorem two_good (hk : ordinary k) (hu : u.valid) :
    ∀ᵐ h ∂(passWord k s u).field k, (upPass k s u h).good ∧ (upPass k s u h).down.good ∧
      ∀ x : ℝ, 0 ≤ x → (upPass k s u h).down.remaining.val x = 0 := by
  have hp : IsProbabilityMeasure ((passWord k s u).field k) := N7_1F.isProb_word k _
  rw [up_eq]
  exact ae_two hk (Eventually.of_forall fun _ => hu) (first (s := s) hk hu)

theorem fresh_up (hk : ordinary k) (hu : u.valid) :
    Pass.fresh ((passWord k s u).field k) k (fun _ => ()) (upPass k s u) := by
  have hp : IsProbabilityMeasure ((passWord k s u).field k) := N7_1F.isProb_word k _
  rw [up_eq]
  exact pass_fresh hk (Eventually.of_forall fun _ => hu) (first (s := s) hk hu)

theorem fresh_down (hk : ordinary k) (hu : u.valid) :
    Pass.fresh ((passWord k s u).field k) k (fun h => (upPass k s u h).endHistory)
      (fun h => (upPass k s u h).down) := by
  have hp : IsProbabilityMeasure ((passWord k s u).field k) := N7_1F.isProb_word k _
  rw [up_eq]
  exact fresh_two hk (Eventually.of_forall fun _ => hu) (first (s := s) hk hu)

/-- **The part of node 7.3 used in Sections 8 and 9.** -/
theorem base (k : ℝ) (hk : ordinary k) (s : Side) (u : Wall) (hu : u.valid) : N8_1Fin.Base k s u where
  valid := hu
  smp := N42_1Fin.sampler
  prob := N7_1F.isProb_word k _
  good := (two_good hk hu).mono fun h hg => ⟨⟨hg.1.1, hg.1.2.1, hg.1.2.2.1, hg.1.2.2.2.1⟩,
    hg.2.1.1, hg.2.1.2.1⟩
  up := fresh_up hk hu
  dn := fresh_down hk hu

end IGBlueprint.Lib.N7_3Fin
