import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N2_7Run
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N8_4FinMir
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 72.2, the input 42.2: a chord does not hit a protected tail

Copied from the other group (`Lib/N42_2_Junction.lean` of the shared main), with our namespace. Their proof.

`junction`: for a legal word the chord ends at the pole, stays in the closed
half-plane, and never hits a real point at distance at least `r` on a side whose
cumulative weights from `r` on are at least `avoid K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin.Leg

open IGBlueprint IGBlueprint.Lib

def Guard (K : ℝ) (v : Word) (p : Curve) :=
  p.trace ⊆ closure half ∧ p.finish = pole ∧
    (∀ t ∈ Ico (0 : ℝ) 1, p.run t ≠ pole) ∧
    ∀ (s : Side) (r : ℝ), 0 < r → (∀ d ≥ r, avoid K ≤ v.cum s d) →
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ s.ray, r ≤ |y| → p.run t ≠ realPt y

def Junction (K : ℝ) :=
  ∀ v : Word, v.legal → ∀ᵐ p ∂paired K v, Guard K v p.1

theorem right_nonneg {w : Word} (hw : w.ordered) {m : ℝ × ℝ} (hm : m ∈ w.right) : 0 ≤ m.1 :=
  ((N7_1K.ordered_iff w).1 hw).2.2 _ hm

theorem cum_right_list (w : Word) (r : ℝ) :
    w.cum .right r = (w.right.map fun m => if |m.1| ≤ r then m.2 else 0).sum :=
  N14_1.cum_list' w .right r

/-- With no right mark in `(a, r]`, the cumulative weight is constant on `[a, r]`. -/
theorem cum_right_const {w : Word} (hw : w.ordered) {a d r : ℝ}
    (h : ∀ m ∈ w.right, m.1 ≤ r → m.1 ≤ a) (had : a ≤ d) (hdr : d ≤ r) :
    w.cum .right d = w.cum .right r := by
  rw [cum_right_list, cum_right_list]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  refine if_congr ?_ rfl rfl
  rw [abs_of_nonneg (right_nonneg hw hm)]
  exact ⟨fun hmd => hmd.trans hdr, fun hmr => (h m hm hmr).trans had⟩

/-- A protected tail is protected from a positive site or from a positive rational number. -/
theorem tail_from_countable {w : Word} (hw : w.ordered) {c r : ℝ} (hr : 0 < r)
    (h : ∀ d ≥ r, c ≤ w.cum .right d) :
    ∃ x, 0 < x ∧ x ≤ r ∧ (∀ d ≥ x, c ≤ w.cum .right d) ∧
      (x ∈ w.sites .right ∨ ∃ ρ : ℚ, x = ρ) := by
  have key : ∀ a, a ≤ r → (∀ m ∈ w.right, m.1 ≤ r → m.1 ≤ a) →
      ∀ d ≥ a, c ≤ w.cum .right d := by
    intro a _ ha d hd
    rcases le_total r d with hrd | hdr
    · exact h d hrd
    · rw [cum_right_const hw ha hd hdr]
      exact h r le_rfl
  set T : Finset (ℝ × ℝ) := w.right.toFinset.filter fun m => 0 < m.1 ∧ m.1 ≤ r with hT
  rcases T.eq_empty_or_nonempty with he | hne
  · obtain ⟨ρ, hρ0, hρr⟩ := exists_rat_btwn hr
    refine ⟨ρ, hρ0, hρr.le, key _ hρr.le fun m hm hmr => ?_, Or.inr ⟨ρ, rfl⟩⟩
    by_contra hn
    have : m ∈ T := Finset.mem_filter.2
      ⟨List.mem_toFinset.2 hm, hρ0.trans (not_le.1 hn), hmr⟩
    rw [he] at this
    simp at this
  · obtain ⟨j, hj, hmax⟩ := T.exists_max_image Prod.fst hne
    obtain ⟨hjm, hj0, hjr⟩ := Finset.mem_filter.1 hj
    refine ⟨j.1, hj0, hjr, key _ hjr fun m hm hmr => ?_,
      Or.inl ⟨j.2, List.mem_toFinset.1 hjm⟩⟩
    rcases (right_nonneg hw hm).lt_or_eq with hm0 | hm0
    · exact hmax m (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hm, hm0, hmr⟩)
    · exact hm0 ▸ hj0.le

/-- `w` with a right mark of weight zero at `ρ`. -/
def addPassive (w : Word) (ρ : ℝ) : Word :=
  ⟨w.left, w.right.orderedInsert (fun a b => a.1 ≤ b.1) (ρ, 0)⟩

theorem cum_addPassive (w : Word) (ρ : ℝ) (s : Side) (r : ℝ) :
    (addPassive w ρ).cum s r = w.cum s r := by
  cases s with
  | left => rfl
  | right =>
    rw [cum_right_list, cum_right_list]
    unfold addPassive
    rw [((List.perm_orderedInsert _ _ _).map _).sum_eq]
    simp

theorem ordered_addPassive {w : Word} (hw : w.ordered) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (addPassive w ρ).ordered := by
  obtain ⟨hL, hR1, hR2⟩ := (N7_1K.ordered_iff w).1 hw
  refine (N7_1K.ordered_iff _).2 ⟨hL, ?_, fun m hm => ?_⟩
  · have : Std.Total (fun a b : ℝ × ℝ => a.1 ≤ b.1) := ⟨fun a b => le_total a.1 b.1⟩
    have : IsTrans (ℝ × ℝ) (fun a b => a.1 ≤ b.1) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
    exact List.Pairwise.orderedInsert _ _ hR1
  · rcases (List.mem_orderedInsert _).1 hm with h | h
    · rw [h]
      exact hρ
    · exact hR2 m h

theorem legal_addPassive {w : Word} (hw : w.legal) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (addPassive w ρ).legal :=
  ⟨ordered_addPassive hw.1 hρ, fun s r hr => by rw [cum_addPassive]; exact hw.2 s r hr⟩

theorem site_addPassive (w : Word) (ρ : ℝ) : ρ ∈ (addPassive w ρ).sites .right :=
  ⟨0, (List.mem_orderedInsert _).2 (Or.inl rfl)⟩

/-- A stage does not reach a protected tail which starts at a positive site. -/
theorem stage_right {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) :
    ∀ᵐ a ∂stageLaw K w, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ ∧
      ∀ x0 ∈ w.sites .right, 0 < x0 → (∀ d ≥ x0, avoid K ≤ w.cum .right d) →
        ∀ y, x0 ≤ y → ∀ t : ℝ≥0, a.η t ≠ (y : ℂ) := by
  have hk : 0 < K := by linarith
  have hgen : ∀ᵐ a ∂stageLaw K w, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 := by
    have hgen_c := N4_6Gen.ae_gen_of_coupled (N37_3.coupled_spec hk hw.1)
    have h1 : ∀ᵐ a ∂(coupled K w).map Prod.fst, a ∈ N4_6Gen.Gen :=
      (ae_map_iff measurable_fst.aemeasurable N4_6Gen.measurableSet_gen).2 hgen_c
    rw [N15_6.coupled_fst hk hw.1] at h1
    exact h1.mono fun a ha => ⟨N4_6Gen.generated_of_mem ha, ha.1.1.1, ha.1.2.1⟩
  have h27 := N2_7.n2_7_of_core K w hk hw.1
    (N2_7Life.core_of_runs hk hw.1 (N2_7Run.core_runs hk hw.1))
  filter_upwards [hgen, N61_1.ae_life_top hk hw, h27] with a ⟨hg, hW, h0⟩ hl hc
  refine ⟨hg, hW, h0, hl, fun x0 hx0 hx0pos htail y hy t ht => ?_⟩
  have hsite : ∀ z ∈ w.sites .right, 0 ≤ z := fun z ⟨b, hb⟩ => right_nonneg hw.1 hb
  have hypos : 0 < y := lt_of_lt_of_le hx0pos hy
  obtain ⟨t0, -, -, -, hsw⟩ := N15_3.first_visit_swallows hW h0 hg hl hypos ht
  have hx0ne : ¬ a.toDrive.exposed x0 t0 := fun h =>
    hsw.2.2.1 (N2_7Run.exposed_of_le a.toDrive hW h0 hx0pos hy h)
  obtain ⟨t1, ht1⟩ := N2_6.exists_swallows_of_not_exposed a.toDrive hW
    (show a.toDrive.W 0 < x0 by change a.W 0 < x0; rw [h0]; exact hx0pos) hx0ne hsw.2.1
  -- the farthest site swallowed at `t1`
  set S : Set ℝ := {x | x ∈ w.sites .right ∧ a.toDrive.swallows x t1} with hS
  have hfin : S.Finite := by
    refine ((w.atSide .right).map Prod.fst).finite_toSet.subset fun x hx => ?_
    obtain ⟨b, hb⟩ := hx.1
    exact List.mem_map.2 ⟨(x, b), hb, rfl⟩
  obtain ⟨x, hxS, hxmax⟩ := hfin.exists_maximalFor id S ⟨x0, hx0, ht1⟩
  have hle : ∀ z ∈ S, z ≤ x := fun z hz => by
    rcases le_total z x with h | h
    · exact h
    · exact hxmax hz h
  have hxpos : 0 < x := lt_of_lt_of_le hx0pos (hle x0 ⟨hx0, ht1⟩)
  have hlast : N2_7.LastSw a.toDrive w .right x t1 := by
    refine ⟨hxS.1, hxS.2, fun z hz hzs => ?_⟩
    rw [abs_of_nonneg (hsite z hz), abs_of_pos hxpos]
    exact hle z ⟨hz, hzs⟩
  have hnear : w.nearerLegal .right x := fun r hr _ => hw.2 _ r hr
  have h1 := hc x t1 hlast hnear
  have h2 := htail x (hle x0 ⟨hx0, ht1⟩)
  linarith

/-- The chord does not hit the protected tail on the right. -/
def RightGuard (K : ℝ) (v : Word) (p : Curve) :=
  p.trace ⊆ closure half ∧ p.finish = pole ∧
    (∀ t ∈ Ico (0 : ℝ) 1, p.run t ≠ pole) ∧
    ∀ r : ℝ, 0 < r → (∀ d ≥ r, avoid K ≤ v.cum .right d) →
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ y : ℝ, r ≤ y → p.run t ≠ realPt y

/-- Avoiding a closed set before the last parameter is a measurable event. -/
theorem measurableSet_avoid_beforeEnd {F : Set Sph} (hF : IsClosed F) :
    MeasurableSet {c : Curve | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ F} := by
  let K (n : ℕ) : Set (ℝ × ℝ) := Icc 0 (1 - 1 / ((n : ℝ) + 1)) ×ˢ {0}
  let E : Set (Sph × Sph) := F ×ˢ univ
  have hK (n : ℕ) : IsCompact (K n) := isCompact_Icc.prod isCompact_singleton
  have hE : IsClosed E := hF.prod isClosed_univ
  have e : {c : Curve | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ F} =
      ⋂ n : ℕ, {c : Curve | ∃ z ∈ K n, (c.run z.1, c.run z.2) ∈ E}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro h n ⟨z, hz, he⟩
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact h z.1 ⟨hz.1.1, by linarith [hz.1.2]⟩ he.1
    · intro h t ht hp
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
      exact h n ⟨(t, 0), ⟨⟨ht.1, by linarith⟩, rfl⟩, ⟨hp, mem_univ _⟩⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (N4_5I.meas_exists (hK n) hE).compl

/-- The closed set of real points from `x` on, together with the pole. -/
def farTail (x : ℝ) : Set Sph := insert pole (realPt '' Ici x)

theorem isClosed_farTail (x : ℝ) : IsClosed (farTail x) := by
  refine (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2 ?_
  have h : (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' farTail x = (fun y : ℝ => (y : ℂ)) '' Ici x := by
    ext z
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      · exact absurd h (OnePoint.coe_ne_infty z)
      · exact ⟨y, hy, OnePoint.coe_injective h⟩
    · rintro ⟨y, hy, rfl⟩
      exact Or.inr ⟨y, hy, rfl⟩
  have h2 : IsClosed ((fun y : ℝ => (y : ℂ)) '' Ici x) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  exact h ▸ h2

theorem chordal_sites {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal K w, c.trace ⊆ closure half ∧ c.finish = pole ∧
      (∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) ∧
      ∀ x0 ∈ w.sites .right, 0 < x0 → (∀ d ≥ x0, avoid K ≤ w.cum .right d) →
        ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ farTail x0 := by
  have hk : 0 < K := by linarith
  set M : Set Curve := {c | c.trace ⊆ closure half} ∩ {c | c.finish = pole} ∩
    {c | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ ({pole} : Set Sph)} ∩
    ⋂ x0 ∈ w.sites .right, {c | 0 < x0 → (∀ d ≥ x0, avoid K ≤ w.cum .right d) →
      ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ farTail x0} with hMdef
  have hsites : (w.sites .right).Countable := by
    refine (((w.atSide .right).map Prod.fst).finite_toSet.subset fun x hx => ?_).countable
    obtain ⟨b, hb⟩ := hx
    exact List.mem_map.2 ⟨(x, b), hb, rfl⟩
  have hM : MeasurableSet M := by
    refine (((?_ : MeasurableSet {c : Curve | c.trace ⊆ closure half}).inter ?_).inter
      (measurableSet_avoid_beforeEnd isClosed_singleton)).inter
      (MeasurableSet.biInter hsites fun x0 _ => ?_)
    · have he : {c : Curve | c.trace ⊆ closure half} =
          Curve.rep ⁻¹' {p : RawCurve | ∀ u, p u ∈ closure half} := by
        ext c
        constructor
        · intro h u
          refine h ⟨(u : ℝ), u.2, ?_⟩
          unfold Curve.run
          rw [dite_eq_left u.2]
        · rintro h _ ⟨t, ht, rfl⟩
          unfold Curve.run
          rw [dite_eq_left ht]
          exact h _
      rw [he]
      have hcl : IsClosed {p : RawCurve | ∀ u, p u ∈ closure half} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun u => isClosed_closure.preimage (continuous_eval_const u)
      exact CurveRepMeasurable.measurable_rep hcl.measurableSet
    · have : BorelSpace Sph := ⟨rfl⟩
      exact (N1_1.measurable_run 1) (measurableSet_singleton pole)
    · by_cases h : 0 < x0 ∧ ∀ d ≥ x0, avoid K ≤ w.cum .right d
      · have he : {c : Curve | 0 < x0 → (∀ d ≥ x0, avoid K ≤ w.cum .right d) →
            ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ farTail x0} =
            {c | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ farTail x0} := by
          ext c
          exact ⟨fun hc => hc h.1 h.2, fun hc _ _ => hc⟩
        rw [he]
        exact measurableSet_avoid_beforeEnd (isClosed_farTail x0)
      · have he : {c : Curve | 0 < x0 → (∀ d ≥ x0, avoid K ≤ w.cum .right d) →
            ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ farTail x0} = univ :=
          eq_univ_of_forall fun c h1 h2 => absurd ⟨h1, h2⟩ h
        rw [he]
        exact MeasurableSet.univ
  have hstage : ∀ᵐ a ∂stageLaw K w, a.path ∈ M := by
    filter_upwards [stage_right hK hw] with a ⟨hg, hW, h0, hl, hmiss⟩
    have hpos : 0 < a.life := by rw [hl]; exact ENNReal.zero_lt_top
    have hrun : ∀ t ∈ Ico (0 : ℝ) 1, ∃ τ : ℝ≥0, a.path.run t = pt (a.η τ) := fun t ht => by
      obtain ⟨τ, -, -, h⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW h0 hpos ht
      exact ⟨τ, h⟩
    have hnp : ∀ t ∈ Ico (0 : ℝ) 1, a.path.run t ∉ ({pole} : Set Sph) := fun t ht h => by
      obtain ⟨τ, hτ⟩ := hrun t ht
      rw [hτ] at h
      exact OnePoint.coe_ne_infty _ h
    refine ⟨⟨⟨N4_1.trace_path_subset hg, ?_⟩, hnp⟩, mem_iInter₂.2 fun x0 hx0 hx0pos htail t ht h => ?_⟩
    · show a.path.finish = pole
      rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)]
      exact N15_2.finish_of_life hg hl
    · rcases h with h | ⟨y, hy, h⟩
      · exact hnp t ht h
      · obtain ⟨τ, hτ⟩ := hrun t ht
        rw [hτ] at h
        exact hmiss x0 hx0 hx0pos htail y hy τ (OnePoint.coe_injective h).symm
  have hc : ∀ᵐ c ∂chordal K w, c ∈ M :=
    (ae_map_iff (PathMeasurable.aemeasurable_path hk hw.1) hM).2 hstage
  filter_upwards [hc] with c hcM
  obtain ⟨⟨⟨htr, hfin⟩, hnp⟩, htails⟩ := hcM
  exact ⟨htr, hfin, fun t ht h => hnp t ht h,
    fun x0 hx0 hx0pos htail t ht => mem_iInter₂.1 htails x0 hx0 hx0pos htail t ht⟩

/-- The chord does not hit the protected tail on the right. -/
theorem chordal_right {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal K w, RightGuard K w c := by
  have hk : 0 < K := by linarith
  have hρ : ∀ᵐ c ∂chordal K w, ∀ ρ : ℚ, (0 : ℝ) < ρ → (∀ d ≥ (ρ : ℝ), avoid K ≤ w.cum .right d) →
      ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ farTail ρ := by
    refine ae_all_iff.2 fun ρ => ?_
    by_cases h : (0 : ℝ) < ρ
    · have hw' := legal_addPassive hw h.le
      have h1 := chordal_sites hK hw'
      rw [← N14_1.chordal_eq_of_cum hk hw.1 hw'.1
        (fun s r _ => (cum_addPassive w _ s r).symm)] at h1
      filter_upwards [h1] with c hc _ htail
      exact hc.2.2.2 _ (site_addPassive w _) h
        (fun d hd => by rw [cum_addPassive]; exact htail d hd)
    · exact Eventually.of_forall fun c h' => absurd h' h
  filter_upwards [chordal_sites hK hw, hρ] with c hc hcρ
  refine ⟨hc.1, hc.2.1, hc.2.2.1, fun r hr htail t ht y hy h => ?_⟩
  obtain ⟨x, hx0, hxr, hxt, hx⟩ := tail_from_countable hw.1 hr htail
  have hmem : c.run t ∈ farTail x := Or.inr ⟨y, hxr.trans hy, h.symm⟩
  rcases hx with hx | ⟨ρ, rfl⟩
  · exact hc.2.2.2 x hx hx0 hxt t ht hmem
  · exact hcρ ρ hx0 hxt t ht hmem

theorem junction (K : ℝ) (hK : 4 < K) : Junction K := by
  intro v hv
  have hk : 0 < K := by linarith
  have hsw : v.swap.legal := ⟨N15_3.ordered_swap hv.1, fun s r hr => by
    rw [N5_4.cum_swap]; exact hv.2 _ r hr⟩
  have hR := chordal_right hK hv
  have hL : ∀ᵐ c ∂chordal K v, RightGuard K v.swap (N1_1.cmap N1_1.iso_mirror c) := by
    have h := chordal_right hK hsw
    rw [N15_3.chordal_swap hk hv.1] at h
    exact ae_of_ae_map (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable h
  have hc : ∀ᵐ c ∂chordal K v, Guard K v c := by
    filter_upwards [hR, hL] with c h1 h2
    refine ⟨h1.1, h1.2.1, h1.2.2.1, fun s r hr htail t ht y hy hry h => ?_⟩
    cases s with
    | right =>
      have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy
      rw [abs_of_pos hy0] at hry
      exact h1.2.2.2 r hr htail t ht y hry h
    | left =>
      have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy
      rw [abs_of_neg hy0] at hry
      refine h2.2.2.2 r hr (fun d hd => ?_) t ht (-y) hry ?_
      · rw [N15_3.cum_swap_right]
        exact htail d hd
      · rw [N1_3.run_cmap, h, N8_4Fin.mirror_real]
  rw [← N15_6.paired_fst hk hv.1] at hc
  exact ae_of_ae_map measurable_fst.aemeasurable hc

end IGBlueprint.Lib.N72_2Fin.Leg
