import IGBlueprint.Lib.PrintedP4Commutation
import IGBlueprint.Lib.N28_2Fin
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N30_4FinIni

/-! IG IV Theorem 1.8 in the upper half plane: an interior line with no stop starts as a graph in a
disc which misses the given traces, and it is joined by flow lines from dense points up to its first
contact with them. The joining follows from the narrow form by adding one last stop to that line at a
time far in its past. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib

/-- **An interior line starts at its point**, and is live at all early times. -/
theorem interior_line_start (z : ℂ) (γ : Ray) (k θ : ℝ) (hf : N28_2Fin.Fine (around hWin z) γ) :
    (∀ᶠ t in atBot, t ∈ (Passage.ray hWin z γ k θ).I) ∧
      Tendsto (Passage.ray hWin z γ k θ).pos atBot (𝓝 z) := by
  have hlive : ∀ t ≤ Ray.endTime (around hWin z) γ 0, Ray.live (around hWin z) γ t :=
    fun t ht => ⟨0, ht⟩
  refine ⟨(eventually_le_atBot _).mono fun t ht => hlive t ht, ?_⟩
  have h0 : Tendsto (γ 0).η atBot (𝓝 0) := (hf.walks.geo 0).1
  have he : (fun t => (γ 0).η t + z) =ᶠ[atBot] (Passage.ray hWin z γ k θ).pos := by
    filter_upwards [eventually_le_atBot (Ray.endTime (around hWin z) γ 0)] with t ht
    have hr := hf.walks.read ht
    have hne : (γ 0).η t ≠ 0 := ((hf.ord 0).2.2 t ht).1
    have he := hf.walks.exp_logPath (hlive t ht) (by rw [hr.2]; exact hne)
    rw [hr.2] at he
    change _ = Complex.exp (deck 0 (Ray.logPath (around hWin z) γ t)) + z
    simp [deck, he]
  simpa using (h0.add_const z).congr' he

/-- Joining survives a larger set. -/
theorem joinedBy_mono {B : Passage} {Z Z' : Set ℂ} {c : Curve} (h : Z ⊆ Z') (hj : joinedBy B Z c) :
    joinedBy B Z' c := by
  obtain ⟨s, u, h1, h2, h3, h4⟩ := hj
  exact ⟨s, u, h1, h2, fun v hv hs => h (h3 v hv hs), h4⟩

/-- A stopping time stays one when a later stop is added to the list. -/
private theorem known_castSucc {Ω R Y : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace R]
    [MeasurableSpace Y] {P : Measure Ω} {N : ℕ} (j : Fin N) (r : Fin N → Ω → R)
    (r' : Fin (N+1) → Ω → R) (hr : ∀ l ω, r' l.castSucc ω = r l ω) (L : Ω → Y) {A : Set Ω}
    (h : Known P (observed (fun ω => (fun l : {l : Fin N // l < j} => r l.1 ω, L ω))) A) :
    Known P (observed (fun ω => (fun l : {l : Fin (N+1) // l < j.castSucc} => r' l.1 ω, L ω))) A := by
  obtain ⟨B, hB, hae⟩ := h
  refine ⟨B, ?_, hae⟩
  let g : ({l : Fin (N+1) // l < j.castSucc} → R) × Y → ({l : Fin N // l < j} → R) × Y :=
    fun p => (fun l => p.1 ⟨l.1.castSucc, Fin.castSucc_lt_castSucc_iff.2 l.2⟩, p.2)
  have hg : Measurable g := (measurable_pi_iff.2 fun l =>
    (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have he : (fun ω => (fun l : {l : Fin N // l < j} => r l.1 ω, L ω))
      = g ∘ fun ω => (fun l : {l : Fin (N+1) // l < j.castSucc} => r' l.1 ω, L ω) := by
    funext ω
    exact Prod.ext (funext fun l => (hr l.1 ω).symm) rfl
  have hle : observed (fun ω => (fun l : {l : Fin N // l < j} => r l.1 ω, L ω))
      ≤ observed (fun ω => (fun l : {l : Fin (N+1) // l < j.castSucc} => r' l.1 ω, L ω)) := by
    rw [he]
    unfold observed
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  exact hle B hB

/-- A fixed event is known from anything. -/
private theorem known_const {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (c : Prop) : Known P m {_ω | c} := by
  refine ⟨{_ω | c}, ?_, ae_of_all _ fun _ => Iff.rfl⟩
  exact @MeasurableSet.const Ω m c

/-- **An interior line with no stop is joined up to its first contact.** -/
theorem unstopped_line_joined (hN : CommutationHalfPlaneNarrow) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField) (hk : flowing k) (hb : b.valid)
    (hG : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (hind : IndependentOver P h (fun ω i => γ i ω)) (hgap : BoundaryNarrow x φ)
    (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hm : ∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hmono : ∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω)
    (rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)))
    (hrec : rec₁ = fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j))
    (hsl : ∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (fun l : {l : Fin N // l < j} => rec₁ l.1 ω,
        linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t})
    (hsr : ∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (fun l : {l : Fin N // l < j} => rec₁ l.1 ω,
        rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t})
    (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray) (hzs : denseList hWin zs)
    (hC : ∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) :
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let all : Ω → Set ℂ := fun ω => ⋃ j, seen j ω
    ∀ᵐ ω ∂P, ∀ i : Fin q, (∀ j, ξ j ≠ .inr i) → z i ∉ all ω →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ∀ t ∈ A.I, (∀ v ∈ A.I, v ≤ t → A.pos v ∉ all ω) →
        ∃ n a c, a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧ (∀ v ∈ Icc a c, A.pos v ∉ all ω) ∧
          joinedBy (Passage.ray hWin (zs n) (C (.inr i) n ω) k (θ i)) (H \ all ω)
            (A.piece a c) := by
  intro seen all
  refine ae_all_iff.2 fun i => ?_
  by_cases hno : ∀ j, ξ j ≠ .inr i
  swap
  · exact ae_of_all _ fun ω h => absurd h hno
  -- one stop more, at the fixed time `-m`
  have key : ∀ m : ℕ, ∀ᵐ ω ∂P,
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i);
      -(m : ℝ) ∈ A.I → A.pos (-(m : ℝ)) ∉ all ω →
        ∀ t, -(m : ℝ) < t → (∀ v ∈ Ioc (-(m : ℝ)) t, v ∈ A.I ∧ A.pos v ∉ all ω) →
          ∃ n a c, -(m : ℝ) < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
            (∀ v ∈ Icc a c, A.pos v ∉ all ω) ∧
            joinedBy (Passage.ray hWin (zs n) (C (.inr i) n ω) k (θ i)) (H \ all ω)
              (A.piece a c) := by
    intro m
    let ξ' : Fin (N+1) → Fin p ⊕ Fin q := Fin.snoc (α := fun _ => Fin p ⊕ Fin q) ξ (.inr i)
    let σ' : Fin (N+1) → Ω → ℝ≥0∞ := Fin.snoc (α := fun _ => Ω → ℝ≥0∞) σ fun _ => 0
    let ρ' : Fin (N+1) → Ω → ℝ := Fin.snoc (α := fun _ => Ω → ℝ) ρ fun _ => -(m : ℝ)
    have ξc : ∀ j : Fin N, ξ' j.castSucc = ξ j := fun j => by simp [ξ']
    have σc : ∀ j : Fin N, σ' j.castSucc = σ j := fun j => by simp [σ']
    have ρc : ∀ j : Fin N, ρ' j.castSucc = ρ j := fun j => by simp [ρ']
    have ξl : ξ' (Fin.last N) = .inr i := by simp [ξ']
    have σl : σ' (Fin.last N) = fun _ => 0 := by simp [σ']
    have ρl : ρ' (Fin.last N) = fun _ => -(m : ℝ) := by simp [ρ']
    let rec' : Fin (N+1) → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ' j ω, linePast (η i) (ζ i) (σ' j ω) ω))
        (fun i => .inr (ρ' j ω, rayPast (z i) (γ i) k (θ i) (ρ' j ω) ω)) (ξ' j)
    have recc : ∀ (j : Fin N) ω, rec' j.castSucc ω = rec₁ j ω := fun j ω => by
      simp only [rec', hrec, ξc, σc, ρc]
    have hm' : ∀ j, AEMeasurable (σ' j) P ∧ AEMeasurable (ρ' j) P := fun j => by
      induction j using Fin.lastCases with
      | last => rw [σl, ρl]; exact ⟨aemeasurable_const, aemeasurable_const⟩
      | cast j => rw [σc, ρc]; exact hm j
    have hσζ' : ∀ j i', ξ' j = .inl i' → ∀ᵐ ω ∂P, σ' j ω ≤ ζ i' ω := fun j i' hj => by
      induction j using Fin.lastCases with
      | last => rw [ξl] at hj; cases hj
      | cast j => rw [ξc] at hj; rw [σc]; exact hσζ j i' hj
    have hmono' : ∀ j l, j < l → ξ' j = ξ' l → ∀ᵐ ω ∂P, σ' j ω ≤ σ' l ω ∧ ρ' j ω ≤ ρ' l ω := by
      intro j l hjl he
      induction j using Fin.lastCases with
      | last => exact absurd hjl (not_lt.2 (Fin.le_last l))
      | cast j =>
        induction l using Fin.lastCases with
        | last => rw [ξc, ξl] at he; exact absurd he (hno j)
        | cast l =>
          rw [ξc, ξc] at he
          rw [σc, σc, ρc, ρc]
          exact hmono j l (Fin.castSucc_lt_castSucc_iff.1 hjl) he
    have hsl' : ∀ j i', ξ' j = .inl i' → ∀ t : ℝ≥0∞, Known P
        (observed (fun ω => (fun l : {l : Fin (N+1) // l < j} => rec' l.1 ω,
          linePast (η i') (ζ i') t ω))) {ω | σ' j ω ≤ t} := by
      intro j i' hj t
      induction j using Fin.lastCases with
      | last => rw [ξl] at hj; cases hj
      | cast j =>
        rw [ξc] at hj
        rw [σc]
        exact known_castSucc j rec₁ rec' recc _ (hsl j i' hj t)
    have hsr' : ∀ j i', ξ' j = .inr i' → ∀ t : ℝ, Known P
        (observed (fun ω => (fun l : {l : Fin (N+1) // l < j} => rec' l.1 ω,
          rayPast (z i') (γ i') k (θ i') t ω))) {ω | ρ' j ω ≤ t} := by
      intro j i' hj t
      induction j using Fin.lastCases with
      | last => rw [ρl]; exact known_const _ (-(m : ℝ) ≤ t)
      | cast j =>
        rw [ξc] at hj
        rw [ρc]
        exact known_castSucc j rec₁ rec' recc _ (hsr j i' hj t)
    obtain ⟨-, M, -, -, hae⟩ := hN Ω P k b h hk hb hG hlaw p q x φ z θ η ζ γ hη hγ hind hgap
      (N+1) ξ' σ' ρ' hm' hσζ' hmono' hsl' hsr' zs C hzs hC
    refine hae.mono fun ω H1 => ?_
    have c4 := H1.2.2.2.1 (Fin.last N) i ξl fun l _ => Fin.le_last l
    let seen' : Fin (N+1) → Set ℂ := fun j =>
      Sum.elim (fun i => lineSeen (η i) (σ' j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ' j) ω) (ξ' j)
    have seenc : ∀ j : Fin N, seen' j.castSucc = seen j ω := fun j => by
      simp only [seen', seen, ξc, σc, ρc]
    have hothers : (⋃ (l) (_ : ξ' l ≠ ξ' (Fin.last N)), seen' l) = all ω := by
      apply Subset.antisymm
      · refine iUnion₂_subset fun l hl => ?_
        induction l using Fin.lastCases with
        | last => exact absurd rfl hl
        | cast l => rw [seenc]; exact subset_iUnion (fun j => seen j ω) l
      · refine iUnion_subset fun j => ?_
        rw [← seenc]
        refine subset_iUnion₂ (s := fun l _ => seen' l) j.castSucc ?_
        rw [ξc, ξl]
        exact hno j
    have hrest : H \ (⋃ j, seen' j) ⊆ H \ all ω := sdiff_subset_sdiff_right
      (iUnion_subset fun j => by rw [← seenc]; exact subset_iUnion seen' j.castSucc)
    have hρ : ρ' (Fin.last N) ω = -(m : ℝ) := by rw [ρl]
    intro A h1 h2 t ht hoff
    change ρ' (Fin.last N) ω ∈ A.I → A.pos (ρ' (Fin.last N) ω) ∉
        (⋃ (l) (_ : ξ' l ≠ ξ' (Fin.last N)), seen' l) →
        tipGerm (z i) (γ i ω) k (θ i) (h ω) (⋃ (l) (_ : ξ' l ≠ ξ' (Fin.last N)), seen' l)
          (H \ ⋃ j, seen' j) (ρ' (Fin.last N) ω) ∧
        ∀ t, ρ' (Fin.last N) ω < t → (∀ v ∈ Ioc (ρ' (Fin.last N) ω) t, v ∈ A.I ∧
            A.pos v ∉ (⋃ (l) (_ : ξ' l ≠ ξ' (Fin.last N)), seen' l)) →
          ∃ n a c, ρ' (Fin.last N) ω < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
            (∀ v ∈ Icc a c, A.pos v ∉ (⋃ (l) (_ : ξ' l ≠ ξ' (Fin.last N)), seen' l)) ∧
            joinedBy (Passage.ray hWin (zs n) (C (ξ' (Fin.last N)) n ω) k (θ i))
              (H \ ⋃ j, seen' j) (A.piece a c) at c4
    rw [hothers, hρ, ξl] at c4
    obtain ⟨n, a, c, ha, hat, htc, hI, hoff', hj⟩ := (c4 h1 h2).2 t ht hoff
    exact ⟨n, a, c, ha, hat, htc, hI, hoff', joinedBy_mono hrest hj⟩
  have hfine : ∀ᵐ ω ∂P, N28_2Fin.Fine (around hWin (z i)) (γ i ω) :=
    N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hk) hk.2
      (N43_1Fin.half_fits hb) (hγ i)
  filter_upwards [ae_all_iff.2 key, hfine] with ω hk' hf _ hz
  intro A t ht hoff
  have hclosed : IsClosed (all ω) := isClosed_iUnion_of_finite fun j => by
    dsimp only [seen]
    cases ξ j <;> exact isClosed_closure
  have hstart := interior_line_start (z i) (γ i ω) k (θ i) hf
  have hev : ∀ᶠ s in atBot, (s ∈ A.I ∧ A.pos s ∉ all ω) ∧ s < t :=
    (hstart.1.and (hstart.2.eventually (hclosed.isOpen_compl.mem_nhds hz))).and
      (eventually_lt_atBot t)
  have hseq : Tendsto (fun m : ℕ => -(m : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := (hseq.eventually hev).exists
  have hdown : ∀ v ≤ t, v ∈ A.I := fun v hv => by
    obtain ⟨n, hn⟩ := ht
    exact ⟨n, hv.trans hn⟩
  obtain ⟨n, a, c, -, hat, htc, hI, hoff', hj⟩ :=
    hk' m h1 h2 t h3 fun v hv => ⟨hdown v hv.2, hoff v (hdown v hv.2) hv.2⟩
  exact ⟨n, a, c, hat, htc, hI, hoff', hj⟩

/-- **An interior line starts as a graph**, in a disc which misses a given closed set. -/
theorem interior_line_graph {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (k : ℝ) (b : Steps)
    (h : Ω → HField) (z : ℂ) (θ : ℝ) (γ : Ω → Ray) (hk : flowing k) (hb : b.valid)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, ∀ Z : Set ℂ, IsClosed Z → z ∉ Z →
      let pr : Seed := .flow k 0 0
      ∀ᶠ m : ℕ in atTop,
        let D : TravelDisk := ⟨z, (1/2 : ℝ)^m⟩
        let g := moveField (around D.collar z) z (θ * pr.σ) (h ω)
        let c := D.graph pr.q z (reduceField (Seed.flow pr.q 0 0).r g)
        insideCompactly D.outer hWin ∧ Disjoint (points D.outer) Z ∧
          ∃ t, Ray.live (around hWin z) (γ ω) t ∧
            Ray.front hWin z (γ ω) t = c.map (translate z) := by
  have hz : z ∈ points hWin := hγ.1
  have h1 : ∀ᵐ ω ∂P, ∀ j : ℕ, _ := ae_all_iff.2 fun j : ℕ =>
    N30_4Fin.ae_first_piece (p := .flow k 0 0) rfl hk (N43_1Fin.half_fits hb) hγ
      (ρ := (1/2 : ℝ)^j) (by positivity)
  filter_upwards [h1] with ω hω Z hZ hzZ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hWin.isOpen.inter hZ.isOpen_compl) z ⟨hz, hzZ⟩
  have hsmall : ∀ᶠ j : ℕ in atTop, 3 * (1/2 : ℝ)^j < ε := by
    have h1 : Tendsto (fun j : ℕ => 3 * (1/2 : ℝ)^j) atTop (𝓝 (3 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 3
    rw [mul_zero] at h1
    exact h1.eventually_lt_const hε
  intro pr
  filter_upwards [hsmall] with j hj
  have h2 := N28_2Fin.inside_disc (q := z) hj
  have hin : insideCompactly (TravelDisk.outer ⟨z, (1/2 : ℝ)^j⟩) hWin :=
    ⟨h2.1, h2.2.trans fun w hw => (hball (by rwa [N28_2Fin.points_ball] at hw)).1⟩
  have hdis : Disjoint (points (TravelDisk.outer ⟨z, (1/2 : ℝ)^j⟩)) Z :=
    disjoint_left.2 fun w hw hw' => by
      have h5 : w ∈ interior (Metric.ball z (3 * (1/2 : ℝ)^j)) := hw
      exact (hball (Metric.ball_subset_ball hj.le (interior_subset h5))).2 hw'
  obtain ⟨t, h3, -, h4⟩ := hω j hin
  exact ⟨hin, hdis, t, h3, h4⟩

/-- **The clause of Theorem 1.8 for an interior line with no stop.** -/
theorem unstopped_line_clause (hN : CommutationHalfPlaneNarrow) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField) (hk : flowing k) (hb : b.valid)
    (hG : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (hind : IndependentOver P h (fun ω i => γ i ω)) (hgap : BoundaryNarrow x φ)
    (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hm : ∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hmono : ∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω)
    (rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)))
    (hrec : rec₁ = fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j))
    (hsl : ∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (fun l : {l : Fin N // l < j} => rec₁ l.1 ω,
        linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t})
    (hsr : ∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (fun l : {l : Fin N // l < j} => rec₁ l.1 ω,
        rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t})
    (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray) (hzs : denseList hWin zs)
    (hC : ∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) :
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let all : Ω → Set ℂ := fun ω => ⋃ j, seen j ω
    ∀ᵐ ω ∂P, ∀ i : Fin q, (∀ j, ξ j ≠ .inr i) → z i ∉ all ω →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      let pr : Seed := .flow k 0 0
      (∀ᶠ m : ℕ in atTop,
        let D : TravelDisk := ⟨z i, (1/2 : ℝ)^m⟩
        let g := moveField (around D.collar (z i)) (z i) (θ i * pr.σ) (h ω)
        let c := D.graph pr.q (z i) (reduceField (Seed.flow pr.q 0 0).r g)
        insideCompactly D.outer hWin ∧ Disjoint (points D.outer) (all ω) ∧
          ∃ t, Ray.live (around hWin (z i)) (γ i ω) t ∧
            Ray.front hWin (z i) (γ i ω) t = c.map (translate (z i))) ∧
      ∀ t ∈ A.I, (∀ v ∈ A.I, v ≤ t → A.pos v ∉ all ω) →
        ∃ n a c, a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧ (∀ v ∈ Icc a c, A.pos v ∉ all ω) ∧
          joinedBy (Passage.ray hWin (zs n) (C (.inr i) n ω) k (θ i)) (H \ all ω)
            (A.piece a c) := by
  intro seen all
  have hj := unstopped_line_joined hN k b h hk hb hG hlaw p q x φ z θ η ζ γ hη hγ hind hgap N ξ σ ρ
    hm hσζ hmono rec₁ hrec hsl hsr zs C hzs hC
  have hg := ae_all_iff.2 fun i => interior_line_graph k b h (z i) (θ i) (γ i) hk hb (hγ i)
  filter_upwards [hj, hg] with ω h1 h2 i hno hz
  have hclosed : IsClosed (all ω) := isClosed_iUnion_of_finite fun j => by
    dsimp only [seen]
    cases ξ j <;> exact isClosed_closure
  exact ⟨h2 i (all ω) hclosed hz, h1 i hno hz⟩

end IGBlueprint.PrintedIV
