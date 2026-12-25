import IGBlueprint.Lib.PrintedP18TurnLine
import IGBlueprint.Lib.PrintedP18Stops
import IGBlueprint.Lib.PrintedP4FullTrace

/-!
# Two samples of the lines of Theorem 1.8 with the same positions

Two samples, perhaps on two probability spaces, show the same positions of all drawn pieces. Then the pieces
are the same sets, and a field with the flow line heights on the pieces of the one has them on the pieces of
the other, up to `2πχ n i` on the line `i` from inside, with one integer `n i` for all pieces of this line
(`turned_of_geo`). On the lines from the real line and on the rest of the real line nothing changes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18Turn

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV.P18
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N62_8Fin

variable {p q N : ℕ} {Ω Ω' : Type}

/-- The same points, angles and order of pieces with other random lines and stops. -/
def _root_.IGBlueprint.PrintedIV.P18.Lines.copy (S : Lines p q N Ω) (h : Ω' → HField)
    (η : Fin p → Ω' → ℝ≥0 → ℂ) (ζ : Fin p → Ω' → ℝ≥0∞) (γ : Fin q → Ω' → Ray) (σ : Fin N → Ω' → ℝ≥0∞)
    (ρ : Fin N → Ω' → EReal) : Lines p q N Ω' :=
  ⟨S.k, S.b, h, S.x, S.φ, S.z, S.θ, η, ζ, γ, S.ξ, σ, ρ, S.zs, fun _ _ _ _ => (default : PlaneRay)⟩

/-- The facts on one sample which are used. -/
structure Fit (S : Lines p q N Ω) (ω : Ω) : Prop where
  ray : ∀ i, Fine (around hWin (S.z i)) (S.γ i ω)
  line : ∀ i, S.ζ i ω ≠ 0 → ∃ τ, Rides (S.line i ω) (S.η i ω) (S.ζ i ω) τ
  cont : ∀ i, ContinuousOn (S.η i ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ S.ζ i ω}
  stop : ∀ j i, S.ξ j = .inl i → S.σ j ω ≤ S.ζ i ω

/-- Flow line heights on all pieces, up to `2πχ n i` on the line `i` from inside, and the given values on the
rest of the real line. -/
def Turned (S : Lines p q N Ω) (ω : Ω) (M : HField) (n : Fin q → ℤ) : Prop :=
  (∀ j i, S.ξ j = .inr i → ∀ u ∈ (S.ray i ω).I, (u : EReal) < S.ρ j ω →
    BankedShift S.k M (S.ray i ω) (S.rest ω) u (2 * π * chi S.k * n i)) ∧
  (∀ j i, S.ξ j = .inl i → ∀ u ∈ (S.line i ω).I,
    (S.line i ω).pos u ∈ S.η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < S.σ j ω} →
      BankedIn S.k M (S.line i ω) (S.rest ω) u) ∧
  ∀ y : ℝ, (∀ j, (y : ℂ) ∉ S.seen j ω) → y ∉ S.b.changes →
    Tendsto (hvalue M) (𝓝[S.rest ω] (y : ℂ)) (𝓝 (S.b.value y))

/-- Flow line heights on all pieces and the given values on the rest of the real line. -/
def Values (S : Lines p q N Ω) (ω : Ω) (M : HField) : Prop :=
  (∀ j i, S.ξ j = .inr i → ∀ u ∈ (S.ray i ω).I, (u : EReal) < S.ρ j ω →
    BankedIn S.k M (S.ray i ω) (S.rest ω) u) ∧
  (∀ j i, S.ξ j = .inl i → ∀ u ∈ (S.line i ω).I,
    (S.line i ω).pos u ∈ S.η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < S.σ j ω} →
      BankedIn S.k M (S.line i ω) (S.rest ω) u) ∧
  ∀ y : ℝ, (∀ j, (y : ℂ) ∉ S.seen j ω) → y ∉ S.b.changes →
    Tendsto (hvalue M) (𝓝[S.rest ω] (y : ℂ)) (𝓝 (S.b.value y))

/-- The points of a line from inside up to a time are the closure of those before it. -/
theorem raySeen_eq {z : ℂ} {a : Ray} {k θ : ℝ} (hf : Fine (around hWin z) a) (t : ℝ) :
    closure ((Passage.ray hWin z a k θ).pos '' ((Passage.ray hWin z a k θ).I ∩ Iic t)) =
      closure ((Passage.ray hWin z a k θ).pos '' ((Passage.ray hWin z a k θ).I ∩ Iio t)) := by
  have hL := hf.logArc 0
  have hcont : ContinuousOn (Passage.ray hWin z a k θ).pos (Passage.ray hWin z a k θ).I :=
    (Complex.continuous_exp.comp_continuousOn hL.cont).add continuousOn_const
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (image_mono (inter_subset_inter_right _ Iio_subset_Iic_self)))
  rintro _ ⟨u, ⟨hu, hut⟩, rfl⟩
  rcases (mem_Iic.1 hut).lt_or_eq with h | rfl
  · exact subset_closure ⟨u, ⟨hu, h⟩, rfl⟩
  · have h1 : ContinuousWithinAt (Passage.ray hWin z a k θ).pos
        ((Passage.ray hWin z a k θ).I ∩ Iio u) u := (hcont u hu).mono inter_subset_left
    refine h1.mem_closure_image ?_
    have h2 : (Passage.ray hWin z a k θ).I ∩ Iio u = Iio u :=
      inter_eq_right.2 fun s hs => hL.low u hu (mem_Iic.2 (le_of_lt hs))
    rw [h2, closure_Iio]
    exact self_mem_Iic

section Compare

variable {S : Lines p q N Ω} {h : Ω' → HField} {η : Fin p → Ω' → ℝ≥0 → ℂ} {ζ : Fin p → Ω' → ℝ≥0∞}
  {γ : Fin q → Ω' → Ray} {σ : Fin N → Ω' → ℝ≥0∞} {ρ : Fin N → Ω' → EReal} {ω : Ω} {ω' : Ω'}

theorem geo_line (hg : (S.copy h η ζ γ σ ρ).geo ω' = S.geo ω) {j : Fin N} {i : Fin p}
    (hj : S.ξ j = .inl i) :
    σ j ω' = S.σ j ω ∧
      linePast (η i) (ζ i) (σ j ω') ω' = linePast (S.η i) (S.ζ i) (S.σ j ω) ω := by
  have e := congrFun hg j
  simp only [Lines.geo, Lines.shows, Lines.copy, hj, Sum.elim_inl, Sum.map_inl, id_eq, Sum.inl.injEq,
    Prod.mk.injEq] at e
  exact e

theorem geo_ray (hg : (S.copy h η ζ γ σ ρ).geo ω' = S.geo ω) {j : Fin N} {i : Fin q}
    (hj : S.ξ j = .inr i) :
    ρ j ω' = S.ρ j ω ∧ ∀ u : ℚ,
      Complex.exp ((if ρ j ω' = ⊤ then rayWhole (S.z i) (γ i) S.k (S.θ i) ω'
        else if ρ j ω' = ⊥ then 0
        else rayPast (S.z i) (γ i) S.k (S.θ i) (ρ j ω').toReal ω') u) =
      Complex.exp ((if S.ρ j ω = ⊤ then rayWhole (S.z i) (S.γ i) S.k (S.θ i) ω
        else if S.ρ j ω = ⊥ then 0
        else rayPast (S.z i) (S.γ i) S.k (S.θ i) (S.ρ j ω).toReal ω) u) := by
  have e := congrFun hg j
  simp only [Lines.geo, Lines.shows, Lines.copy, hj, Sum.elim_inr, Sum.map_inr, Prod.map_apply, id_eq,
    Sum.inr.injEq, Prod.mk.injEq] at e
  exact ⟨e.1, fun u => congrFun e.2 u⟩

/-- The times before the last stop of the line `i` from inside. -/
def early (S : Lines p q N Ω) (i : Fin q) (ω : Ω) : Set ℝ :=
  {u | ∃ j, S.ξ j = .inr i ∧ (u : EReal) < S.ρ j ω}

theorem isOpen_early (S : Lines p q N Ω) (i : Fin q) (ω : Ω) : IsOpen (early S i ω) := by
  have e : early S i ω = ⋃ (j) (_ : S.ξ j = .inr i), ((↑) : ℝ → EReal) ⁻¹' Iio (S.ρ j ω) := by
    ext u
    simp [early]
  rw [e]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_Iio.preimage continuous_coe_real_ereal

theorem rays_of_geo (hf : Fit S ω) (hf' : Fit (S.copy h η ζ γ σ ρ) ω')
    (hg : (S.copy h η ζ γ σ ρ).geo ω' = S.geo ω) (i : Fin q) :
    (S.ray i ω).I ∩ early S i ω = ((S.copy h η ζ γ σ ρ).ray i ω').I ∩ early S i ω ∧
    ∃ n : ℤ, Reclock (S.ray i ω) ((S.copy h η ζ γ σ ρ).ray i ω') ((S.ray i ω).I ∩ early S i ω) id
      (fullTurn * n) := by
  refine reclock_ray (hf.ray i) (hf'.ray i) (isOpen_early S i ω) ?_ ?_
  · rintro t ⟨j, hj, ht⟩ u hu
    exact ⟨j, hj, (EReal.coe_le_coe_iff.2 hu).trans_lt ht⟩
  · rintro u ⟨j, hj, hu⟩
    obtain ⟨e1, e2⟩ := geo_ray hg hj
    have e3 := e2 u
    rw [e1] at e3
    by_cases htop : S.ρ j ω = ⊤
    · simp only [ite_eq_left htop, rayWhole] at e3
      exact e3.symm
    · have hbot : S.ρ j ω ≠ ⊥ := fun hb => by
        rw [hb] at hu
        exact not_lt_bot hu
      have hle : min (u : ℝ) (S.ρ j ω).toReal = u := by
        refine min_eq_left (EReal.coe_le_coe_iff.1 ?_)
        rw [EReal.coe_toReal htop hbot]
        exact hu.le
      simp only [ite_eq_right htop, ite_eq_right hbot, rayPast, hle] at e3
      exact e3.symm

theorem line_eqOn (hf : Fit S ω) (hf' : Fit (S.copy h η ζ γ σ ρ) ω')
    (hg : (S.copy h η ζ γ σ ρ).geo ω' = S.geo ω) {j : Fin N} {i : Fin p} (hj : S.ξ j = .inl i) :
    EqOn (η i ω') (S.η i ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ S.σ j ω} := by
  obtain ⟨e1, e2⟩ := geo_line hg hj
  have hs : S.σ j ω ≤ S.ζ i ω := hf.stop j i hj
  have hs' : S.σ j ω ≤ ζ i ω' := e1 ▸ hf'.stop j i hj
  refine P4R1D.eqOn_of_linePast ((hf'.cont i).mono fun t ht => le_trans ht hs')
    ((hf.cont i).mono fun t ht => le_trans ht hs) fun u => ?_
  have h2 := congrFun (congrArg Prod.snd e2) u
  rw [e1] at h2
  simp only [linePast] at h2
  rwa [min_eq_left ((min_le_right _ _).trans hs), min_eq_left ((min_le_right _ _).trans hs')] at h2

/-- The pieces are the same sets. -/
theorem seen_of_geo (hf : Fit S ω) (hf' : Fit (S.copy h η ζ γ σ ρ) ω')
    (hg : (S.copy h η ζ γ σ ρ).geo ω' = S.geo ω) (j : Fin N) :
    (S.copy h η ζ γ σ ρ).seen j ω' = S.seen j ω := by
  rcases hj : S.ξ j with i | i
  · have e1 := (geo_line hg hj).1
    have e2 := line_eqOn hf hf' hg hj
    simp only [Lines.seen, Lines.copy, hj, Sum.elim_inl, lineSeen]
    rw [e1, e2.image_eq]
  · have e1 := (geo_ray hg hj).1
    obtain ⟨hI, n, hR⟩ := rays_of_geo hf hf' hg i
    have hpos : EqOn ((S.copy h η ζ γ σ ρ).ray i ω').pos (S.ray i ω).pos ((S.ray i ω).I ∩ early S i ω) :=
      fun u hu => hR.pos u hu
    simp only [Lines.seen, Lines.copy, hj, Sum.elim_inr, e1]
    by_cases htop : S.ρ j ω = ⊤
    · simp only [ite_eq_left htop, rayAll]
      have hu : early S i ω = univ := eq_univ_of_forall fun u => ⟨j, hj, by rw [htop]; exact EReal.coe_lt_top u⟩
      rw [hu, inter_univ, inter_univ] at hI
      rw [hu, inter_univ] at hpos
      show closure (((S.copy h η ζ γ σ ρ).ray i ω').pos '' ((S.copy h η ζ γ σ ρ).ray i ω').I) =
        closure ((S.ray i ω).pos '' (S.ray i ω).I)
      rw [← hI, hpos.image_eq]
    · by_cases hbot : S.ρ j ω = ⊥
      · simp only [ite_eq_right htop, ite_eq_left hbot]
      · simp only [ite_eq_right htop, ite_eq_right hbot, raySeen, e1]
        set t := (S.ρ j ω).toReal with ht
        have hsub : Iio t ⊆ early S i ω := fun u hu => ⟨j, hj, by
          rw [← EReal.coe_toReal htop hbot]
          exact EReal.coe_lt_coe_iff.2 hu⟩
        have hII : (S.ray i ω).I ∩ Iio t = ((S.copy h η ζ γ σ ρ).ray i ω').I ∩ Iio t := by
          rw [← inter_eq_right.2 hsub, ← inter_assoc, hI, inter_assoc]
        refine (raySeen_eq (hf'.ray i) t).trans (Eq.trans ?_ (raySeen_eq (hf.ray i) t).symm)
        show closure (((S.copy h η ζ γ σ ρ).ray i ω').pos '' (((S.copy h η ζ γ σ ρ).ray i ω').I ∩ Iio t)) =
          closure ((S.ray i ω).pos '' ((S.ray i ω).I ∩ Iio t))
        rw [← hII, (hpos.mono (inter_subset_inter_right _ hsub)).image_eq]

theorem rest_of_geo (hf : Fit S ω) (hf' : Fit (S.copy h η ζ γ σ ρ) ω')
    (hg : (S.copy h η ζ γ σ ρ).geo ω' = S.geo ω) : (S.copy h η ζ γ σ ρ).rest ω' = S.rest ω := by
  unfold Lines.rest Lines.all
  rw [iUnion_congr fun j => seen_of_geo hf hf' hg j]

/-- **Two samples with the same positions**: a field with the flow line heights on the pieces of the one has
them on the pieces of the other, up to one number of turns for each line from inside. -/
theorem turned_of_geo (hf : Fit S ω) (hf' : Fit (S.copy h η ζ γ σ ρ) ω')
    (hg : (S.copy h η ζ γ σ ρ).geo ω' = S.geo ω) {M : HField}
    (hv : Values (S.copy h η ζ γ σ ρ) ω' M) : ∃ n : Fin q → ℤ, Turned S ω M n := by
  obtain ⟨v1, v2, v3⟩ := hv
  rw [rest_of_geo hf hf' hg] at v1 v2 v3
  choose hI n hR using rays_of_geo hf hf' hg
  refine ⟨n, fun j i hj u hu hlt => ?_, fun j i hj u hu hmem => ?_, fun y hy hb => ?_⟩
  · have hu1 : u ∈ (S.ray i ω).I ∩ early S i ω := ⟨hu, j, hj, hlt⟩
    have hu2 : u ∈ ((S.copy h η ζ γ σ ρ).ray i ω').I := (hI i ▸ hu1).1
    have hlt' : (u : EReal) < ρ j ω' := (geo_ray hg hj).1 ▸ hlt
    have h1 := (hR i).bankedShift hu1 (k := S.k) M (S.rest ω) (v1 j i hj u hu2 hlt')
    have e : chi S.k * (fullTurn * (n i : ℝ)) = 2 * π * chi S.k * n i := by
      unfold fullTurn
      ring
    rwa [e] at h1
  · obtain ⟨t, ht, e⟩ := hmem
    have ht' : (t : ℝ≥0∞) < S.σ j ω := ht
    have e1 : σ j ω' = S.σ j ω := (geo_line hg hj).1
    have hs : S.σ j ω ≤ S.ζ i ω := hf.stop j i hj
    have hs' : S.σ j ω ≤ ζ i ω' := e1 ▸ hf'.stop j i hj
    have h0 : 0 < S.σ j ω := zero_le.trans_lt ht'
    obtain ⟨τ, hτ⟩ := hf.line i (h0.trans_le hs).ne'
    obtain ⟨τ', hτ'⟩ := hf'.line i (h0.trans_le hs').ne'
    have hE := line_eqOn hf hf' hg hj
    obtain ⟨g, hG⟩ := reclock_line hτ hτ' rfl hs hs' fun t ht => hE (show (t : ℝ≥0∞) ≤ _ from ht.le)
    have hu1 : u ∈ Ioo (0 : ℝ) 1 := hτ.I ▸ hu
    have hu2 : u ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hu1
    have hτu : τ u = t := hτ.inj (hτ.lt u hu2) (ht'.trans_le hs) ((hτ.pos u hu2).symm.trans e.symm)
    have huS : u ∈ upTo τ (S.σ j ω) := ⟨hu1, by rw [hτu]; exact ht'⟩
    refine hG.banked huS M (S.rest ω) (v2 j i hj (g u) (hG.live u huS) ⟨t, ?_, ?_⟩)
    · show (t : ℝ≥0∞) < σ j ω'
      rw [e1]
      exact ht'
    · rw [hG.pos u huS, ← e]
      exact hE (show (t : ℝ≥0∞) ≤ _ from ht'.le)
  · exact v3 y (fun j => by rw [seen_of_geo hf hf' hg j]; exact hy j) hb

end Compare

/-- Almost every sample of the lines is as asked. -/
theorem ae_fit [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Lines p q N Ω}
    (hk : flowing S.k) (hb : S.b.valid)
    (hη : ∀ i, InteractingSLE.IsFlowLine S.k S.b.value S.b.changes (S.x i) (S.φ i) P S.h (S.η i) (S.ζ i))
    (hγ : ∀ i, RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) P (S.z i) (S.θ i) S.h (S.γ i))
    (hσ : ∀ j i, S.ξ j = .inl i → ∀ᵐ ω ∂P, S.σ j ω ≤ S.ζ i ω) : ∀ᵐ ω ∂P, Fit S ω := by
  have h4 : ∀ᵐ ω ∂P, ∀ j i, S.ξ j = .inl i → S.σ j ω ≤ S.ζ i ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => by
      by_cases hj : S.ξ j = .inl i
      · exact (hσ j i hj).mono fun ω h _ => h
      · exact ae_of_all _ fun ω h => absurd h hj
  filter_upwards [ae_all_iff.2 fun i => ae_ray_fine hk hb (hγ i), ae_all_iff.2 fun i => ae_rides hk (hη i),
    ae_all_iff.2 fun i => ae_line_continuous (hη i), h4] with ω h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end IGBlueprint.PrintedIV.P18Turn
