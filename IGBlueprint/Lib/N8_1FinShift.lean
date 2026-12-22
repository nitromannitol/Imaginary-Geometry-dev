import IGBlueprint.Lib.N8_1FinCover
import IGBlueprint.Lib.ChartChoice

/-!
# Node 8.1, the coupling of moved chords

`shift_coupling`: for moving words with allowed splits there are couplings of the chord laws under
which the second chord is, with probability tending to one, the first one dilated by the factor
read off its end point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint IGBlueprint.Lib.N6_3Fin

variable {w : Word} {v : ℕ → Word}

theorem exists_sep (F : Finset ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ρ ≤ |a - b| := by
  by_cases h : F.offDiag.Nonempty
  · obtain ⟨p, hp, hmin⟩ := F.offDiag.exists_min_image (fun p => |p.1 - p.2|) h
    refine ⟨|p.1 - p.2|, abs_pos.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2),
      fun a ha b hb hab => hmin (a, b) (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)⟩
  · refine ⟨1, one_pos, fun a ha b hb hab => absurd ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩ h⟩

theorem labFac_tendsto (hM : Moving w v) (ℓ : Lab w v) :
    Tendsto (fun n => labFac (v n) ℓ) atTop (𝓝 1) := by
  cases ℓ with
  | none => exact tendsto_const_nhds
  | some x => exact fac_tendsto hM.2.2.2.2 _

theorem labFac_pos (hM : Moving w v) (n : ℕ) (ℓ : Lab w v) : 0 < labFac (v n) ℓ := by
  cases ℓ with
  | none => exact one_pos
  | some x => exact fac_pos hM.1.1 (hM.2.1 n).1 (hM.2.2.2.1 n) _

/-- At a label the factor moves the mark. -/
theorem labFac_mul (hM : Moving w v) (n : ℕ) (x : {x : ℝ // x ∈ mk w ∧ ¬ SplitAt w v x}) {s : Side}
    {i : ℕ} (hi : position w s i = x) :
    position (v n) s i = labFac (v n) (some x : Lab w v) * x := by
  have h0 : position w s i ≠ 0 := by rw [hi]; exact (mem_mk.1 x.2.1).1
  have := fac_mul (v := v n) hM.1.1 h0 fun j hj => by
    by_contra hne
    exact x.2.2 ⟨(mem_mk.1 x.2.1).1, s, j, i, hj.trans hi, hi, n, hne⟩
  rw [hi] at this
  exact this

/-- The moved word read in the scale of the label. -/
def resc (v' : Word) (ℓ : Lab w v) : Word := N61_1.wdil (labFac v' ℓ)⁻¹ v'

theorem position_resc (v' : Word) (ℓ : Lab w v) (s : Side) (i : ℕ) :
    position (resc v' ℓ) s i = (labFac v' ℓ)⁻¹ * position v' s i := position_wdil _ _ _ _

theorem dil_cancel {a : ℝ} (ha : a ≠ 0) (p : Sph) : dilation a (dilation a⁻¹ p) = p := by
  have := congrFun (N61_1.dil_inv_comp (inv_ne_zero ha)) p
  rwa [inv_inv] at this

theorem map_dil_cancel {a : ℝ} (ha : 0 < a) (c : Curve) :
    (c.map (dilation a⁻¹)).map (dilation a) = c := by
  have := N61_1.map_map_dil (inv_pos.2 ha) c
  rwa [inv_inv] at this

/-- **The comparison at every label.** -/
theorem compare_label (hM : Moving w v) {ρ : ℝ}
    (hρ : ∀ a ∈ insert 0 (mk w), ∀ b ∈ insert 0 (mk w), a ≠ b → ρ ≤ |a - b|) {δ η : ℝ}
    (hδ : 0 < δ) (hδρ : 3 * δ < ρ) (hη : 0 < η) (hηδ : η ≤ δ / 4) :
    ∀ᶠ n in atTop, ∀ ℓ : Lab w v,
      (boxOf (others ℓ) δ).comparison w (resc (v n) ℓ) (η / δ) := by
  rw [eventually_all]
  intro ℓ
  have hlim : ∀ s i, Tendsto (fun n => position (resc (v n) ℓ) s i) atTop (𝓝 (position w s i)) := by
    intro s i
    have := ((labFac_tendsto hM ℓ).inv₀ one_ne_zero).mul (hM.2.2.2.2 s i)
    simpa [position_resc] using this
  have hsnd : ∀ n s, ((resc (v n) ℓ).atSide s).map Prod.snd = (w.atSide s).map Prod.snd :=
    fun n s => (snd_wdil _ _ s).trans (hM.2.2.1 n s)
  filter_upwards [unif_position hsnd hlim hη] with n hn
  have hpos := labFac_pos hM n ℓ
  have hready : (resc (v n) ℓ).ready := ready_wdil (inv_pos.2 hpos) (hM.2.1 n)
  refine compare hM.1 hready (hsnd n) (fun s i => ?_) hδ hη.le hηδ
    (fun a ha => mem_mk.1 (others_iff.1 ha).1) (fun a ha b hb hab => ?_) fun s i => ?_
  · rw [position_resc, mul_eq_zero, hM.2.2.2.1 n s i]
    simp [hpos.ne']
  · refine hδρ.trans_le (hρ a (Finset.mem_insert_of_mem (others_iff.1 ha).1) b ?_ hab)
    by_cases h0 : b = 0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_mk.2 ⟨h0, hb.resolve_left h0⟩)
  · by_cases h0 : position w s i = 0
    · left
      rw [position_resc, (hM.2.2.2.1 n s i).1 h0, h0, mul_zero]
    by_cases hx : ∃ x, ℓ = some x ∧ position w s i = x
    · left
      obtain ⟨x, rfl, hx⟩ := hx
      rw [position_resc, labFac_mul hM n x hx, ← mul_assoc, inv_mul_cancel₀ hpos.ne',
        one_mul, hx]
    · right
      push Not at hx
      exact ⟨others_iff.2 ⟨mem_mk.2 ⟨h0, s, i, rfl⟩, hx⟩, (hn s i).le⟩

/-- The event of a label read on the moved chord. -/
def Fv (v' : Word) (δ : ℝ) (ℓ : Lab w v) : Set Curve :=
  {c | c.map (dilation (labFac v' ℓ)⁻¹) ∈ Ev δ ℓ}

theorem finish_of_fv (hM : Moving w v) {n : ℕ} {δ : ℝ} {x : {x : ℝ // x ∈ mk w ∧ ¬ SplitAt w v x}}
    {c : Curve} (hc : c ∈ Fv (v n) δ (some x : Lab w v)) :
    c.finish = realPt (labFac (v n) (some x : Lab w v) * x) := by
  have hp := labFac_pos hM n (some x)
  have h1 : (c.map (dilation (labFac (v n) (some x : Lab w v))⁻¹)).finish = realPt x := hc.2 x rfl
  rw [N6_3Fin.map_finish_of (N61_1.continuous_dilation (inv_ne_zero hp.ne'))] at h1
  rw [← N61_1.dilation_realPt, ← h1, dil_cancel hp.ne']

theorem measurable_dil {a : ℝ} (ha : a ≠ 0) : Measurable fun c : Curve => c.map (dilation a) :=
  N61_1.measurable_cmap (N61_1.continuous_dilation ha)

theorem fv_disjoint (hM : Moving w v) {ρ : ℝ}
    (hρ : ∀ a ∈ insert 0 (mk w), ∀ b ∈ insert 0 (mk w), a ≠ b → ρ ≤ |a - b|) {δ : ℝ}
    (hδ : 0 < δ) (hδρ : 3 * δ < ρ) :
    ∀ᶠ n in atTop, Pairwise fun ℓ ℓ' : Lab w v => Disjoint (Fv (v n) δ ℓ) (Fv (v n) δ ℓ') := by
  have h1 : ∀ᶠ n in atTop, ∀ x : {x : ℝ // x ∈ mk w ∧ ¬ SplitAt w v x},
      |labFac (v n) (some x : Lab w v) * x - x| < δ := by
    rw [eventually_all]
    intro x
    have h := ((labFac_tendsto hM (some x)).mul_const (x : ℝ)).sub_const (x : ℝ)
    rw [one_mul, sub_self] at h
    have := Metric.tendsto_nhds.1 h δ hδ
    simpa [Real.dist_eq] using this
  filter_upwards [h1] with n hn
  have key : ∀ x : {x : ℝ // x ∈ mk w ∧ ¬ SplitAt w v x},
      Disjoint (Fv (v n) δ (none : Lab w v)) (Fv (v n) δ (some x)) := by
    refine fun x => Set.disjoint_left.2 fun c hc hc' => ?_
    have hf := finish_of_fv hM hc'
    have h2 : c ∈ Miss (boxOf (others (none : Lab w v)) δ).union := by
      have h3 := hc.1
      rwa [show labFac (v n) (none : Lab w v) = 1 from rfl, inv_one, ChartChoice.dilation_one,
        N61_1.map_id_curve] at h3
    refine Set.disjoint_left.1 h2 (finish_mem c) ?_
    rw [hf, realPt_mem_boxOf]
    exact ⟨x, others_iff.2 ⟨x.2.1, fun y hy => by cases hy⟩, (hn x).le⟩
  intro ℓ ℓ' hne
  cases ℓ with
  | none =>
    cases ℓ' with
    | none => exact absurd rfl hne
    | some y => exact key y
  | some x =>
    cases ℓ' with
    | none => exact (key x).symm
    | some y =>
      refine Set.disjoint_left.2 fun c hc hc' => ?_
      have h2 := realPt_inj ((finish_of_fv hM hc).symm.trans (finish_of_fv hM hc'))
      have h3 : (x : ℝ) ≠ y := fun h => hne (by rw [Subtype.ext h])
      have h4 := hρ x (Finset.mem_insert_of_mem x.2.1) y (Finset.mem_insert_of_mem y.2.1) h3
      have h5 := hn x
      have h6 := hn y
      rw [← h2, abs_sub_comm] at h6
      have h7 := abs_sub_le (x : ℝ) (labFac (v n) (some x : Lab w v) * x) y
      rw [abs_sub_comm (x : ℝ) (labFac (v n) (some x : Lab w v) * x),
        abs_sub_comm (labFac (v n) (some x : Lab w v) * x) (y : ℝ)] at h7
      linarith

/-- The dilated chord is a measurable function of the chord. -/
theorem measurable_shiftC (w' v' : Word) (h0 : ∀ p, fac w' v' p ≠ 0) :
    Measurable (shiftC w' v') := by
  have := PathMeasurable.sph_borel
  have hfin : (range fun p : Sph => fac w' v' p).Countable := by
    have : (range fun p : Sph => fac w' v' p) ⊆ insert 1 ((fac w' v') '' (realPt '' (mk w' : Set ℝ))) := by
      rintro _ ⟨p, rfl⟩
      by_cases h : atSite w' p
      · obtain ⟨x, hx, rfl⟩ := atSite_real h
        exact .inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · exact .inl (fac_of_not h)
    exact ((((mk w').finite_toSet.image _).image _).insert 1).countable.mono this
  have hm : Measurable (fac w' v') := by
    refine (measurable_const (a := (1 : ℝ))).measurable_of_countable_ne ?_
    refine (((mk w').finite_toSet.image realPt).subset fun p hp => ?_).countable
    by_cases h : atSite w' p
    · obtain ⟨x, hx, rfl⟩ := atSite_real h
      exact ⟨x, hx, rfl⟩
    · exact absurd (fac_of_not h).symm hp
  intro B hB
  have : shiftC w' v' ⁻¹' B = ⋃ r ∈ range fun p : Sph => fac w' v' p,
      ({c : Curve | fac w' v' c.finish = r} ∩ {c : Curve | c.map (dilation r) ∈ B}) := by
    ext c
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨_, ⟨c.finish, rfl⟩, rfl, h⟩, fun ⟨r, _, h1, h2⟩ => by
      unfold shiftC; rw [h1]; exact h2⟩
  rw [this]
  refine MeasurableSet.biUnion hfin fun r hr => ?_
  obtain ⟨p, rfl⟩ := hr
  exact ((hm.comp N17_2Ends.continuous_finish.measurable) (measurableSet_singleton _)).inter
    (measurable_dil (h0 p) hB)

end IGBlueprint.Lib.N8_1Fin
