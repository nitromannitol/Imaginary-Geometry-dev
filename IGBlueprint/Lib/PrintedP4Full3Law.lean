import IGBlueprint.Lib.PrintedP4Full3Defs
import IGBlueprint.Lib.PrintedP4UnionFullDef

/-!
# Version 3 of the full form: the law of the field given the record and the mean

The induction of `unionLawFull_holds`, with stops in `[-∞, ∞]` and the set of whole lines chosen by
`ω`. The stop `-∞` is read from the earlier pieces, as an event known to them. A stop `∞` is read as
every other stop of an interior line: the reading time is below `∞` unless the line read from the
field off `W` misses the closure of `W`, and then the reading ends with the line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

/-- A live point of an interior line is a limit of its points at earlier rational times. -/
private theorem mem_closure_earlier {V : Window} {z : ℂ} {γ : Ray} (F : RayFacts V z γ) {s : ℝ}
    (hs : Ray.live V γ s) :
    Complex.exp (Ray.logPath V γ s) + z ∈
      closure ((fun u => Complex.exp (Ray.logPath V γ u) + z) ''
        (Iio s ∩ range ((↑) : ℚ → ℝ))) := by
  have hfc : ContinuousOn (fun u => Complex.exp (Ray.logPath V γ u) + z) {u | Ray.live V γ u} :=
    (Complex.continuous_exp.comp_continuousOn F.cont).add continuousOn_const
  refine ((hfc s hs).mono fun u hu => rayLive_mono (le_of_lt hu.1) hs).mem_closure_image ?_
  have h1 : closure (Iio s) ⊆ closure (Iio s ∩ range ((↑) : ℚ → ℝ)) :=
    closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio) isClosed_closure
  exact h1 (by rw [closure_Iio]; exact self_mem_Iic)

/-- The reading of an interior line off `W`: the whole line misses the closure of `W` when the
points read do, and then the reading ends with the line. -/
private theorem whole_of_read {V : Window} {z : ℂ} {γ : Ray} {W : Set ℂ} {T : EReal}
    {L : ℝ → ℂ} (hF : RayFacts V z γ) (hWc : IsCompact (closure W))
    (h1 : ∀ t : ℝ, (t : EReal) < T → Ray.live V γ t ∧ Ray.logPath V γ t = L t)
    (h2 : ∀ t : ℝ, T ≤ t → Ray.live V γ t → ∃ τ : ℝ, (τ : EReal) = T ∧ Ray.live V γ τ ∧
      Complex.exp (Ray.logPath V γ τ) + z ∈ closure W) :
    (Disjoint (closure ((fun s => Complex.exp (Ray.logPath V γ s) + z) '' {s | Ray.live V γ s}))
          (closure W) ↔
        Clear (closure W) {y | ∃ c : ℚ, (((c : ℝ)) : EReal) < T ∧ y = Complex.exp (L c) + z}) ∧
      (Clear (closure W) {y | ∃ c : ℚ, (((c : ℝ)) : EReal) < T ∧ y = Complex.exp (L c) + z} →
        ∀ t : ℝ, Ray.live V γ t ↔ (t : EReal) < T) := by
  set f : ℝ → ℂ := fun s => Complex.exp (Ray.logPath V γ s) + z with hf
  set R : Set ℂ := {y | ∃ c : ℚ, (((c : ℝ)) : EReal) < T ∧ y = Complex.exp (L c) + z} with hR
  have hsub : R ⊆ f '' {s | Ray.live V γ s} := by
    rintro y ⟨c, hc, rfl⟩
    exact ⟨c, (h1 c hc).1, by simp only [hf, (h1 c hc).2]⟩
  have hmem : ∀ s : ℝ, Ray.live V γ s → (∀ u : ℝ, u < s → (u : EReal) < T) → f s ∈ closure R := by
    intro s hs hlt
    refine closure_mono ?_ (mem_closure_earlier hF hs)
    rintro _ ⟨u, ⟨hus, c, rfl⟩, rfl⟩
    have hc := hlt c hus
    refine ⟨c, hc, ?_⟩
    show Complex.exp (Ray.logPath V γ (c : ℝ)) + z = _
    rw [(h1 c hc).2]
  have hbefore : Clear (closure W) R → ∀ t : ℝ, Ray.live V γ t ↔ (t : EReal) < T := by
    intro hcl t
    refine ⟨fun hlv => ?_, fun h => (h1 t h).1⟩
    by_contra hc
    obtain ⟨τ, hτ, hτl, hτW⟩ := h2 t (not_lt.1 hc) hlv
    refine Set.disjoint_left.1 ((clear_iff hWc _).1 hcl) (hmem τ hτl fun u hu => ?_) hτW
    rw [← hτ]
    exact EReal.coe_lt_coe_iff.2 hu
  refine ⟨⟨fun hdj => (clear_iff hWc _).2 (hdj.mono_left (closure_mono hsub)), fun hcl => ?_⟩,
    hbefore⟩
  refine ((clear_iff hWc _).1 hcl).mono_left (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨s, hs, rfl⟩
  refine hmem s hs fun u hu => ?_
  exact (EReal.coe_lt_coe_iff.2 hu).trans ((hbefore hcl s).1 hs)

private theorem rayAll_eq {Ω : Type} (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω) :
    rayAll z γ k θ ω = closure ((Passage.ray hWin z (γ ω) k θ).pos ''
      (Passage.ray hWin z (γ ω) k θ).I) := rfl

/-- The trace of a whole interior line is the closure of its recorded points. -/
private theorem closure_rayWhole {Ω : Type} (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω)
    (F : RayFacts (around hWin z) z (γ ω)) :
    closure (rayPoints z (rayWhole z γ k θ ω)) = rayAll z γ k θ ω := by
  obtain ⟨hI, hpos⟩ := ray_passage z (γ ω) k θ
  rw [rayAll_eq, hI, hpos]
  set V := around hWin z with hV
  set f : ℝ → ℂ := fun s => Complex.exp (Ray.logPath V (γ ω) s) + z with hf
  have hrec : ∀ q : ℚ, rayWhole z γ k θ ω q =
      if Ray.live V (γ ω) q then Ray.logPath V (γ ω) q else 0 := by
    intro q
    unfold rayWhole
    rw [hI]
    rfl
  refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro x ⟨q, hq0, rfl⟩
    rw [hrec q] at hq0 ⊢
    split_ifs at hq0 ⊢ with hl
    · exact ⟨_, hl, rfl⟩
    · exact absurd rfl hq0
  · rintro _ ⟨s, hsl, rfl⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hfc : ContinuousOn f {u | Ray.live V (γ ω) u} :=
      (Complex.continuous_exp.comp_continuousOn F.cont).add continuousOn_const
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hfc s hsl) ε hε
    obtain ⟨q, hq1, hq2, hq0⟩ : ∃ q : ℚ, s - δ < q ∧ (q : ℝ) < s ∧
        Ray.logPath V (γ ω) q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨n, hn⟩ := id hsl
      have hsub : Ioo (s - δ) s ⊆ {u | Ray.live V (γ ω) u} := fun u hu => rayLive_mono hu.2.le hsl
      have hz0 : EqOn (Ray.logPath V (γ ω)) 0 (Ioo (s - δ) s) := by
        have hD : EqOn (Ray.logPath V (γ ω)) 0 (Ioo (s - δ) s ∩ range ((↑) : ℚ → ℝ)) := by
          rintro u ⟨hu, q, rfl⟩
          exact hcon q hu.1 hu.2
        refine hD.of_subset_closure (F.cont.mono hsub) continuousOn_const inter_subset_left ?_
        exact Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      have h1 : s - δ < s - δ / 2 := by linarith
      have h2 : s - δ / 2 < s - δ / 4 := by linarith
      have h3 : s - δ / 4 < s := by linarith
      have heta : ∀ u ∈ Ioo (s - δ) s, (γ ω n).η u = 1 := by
        intro u hu
        rw [← (F.stage n).2.2 u (hu.2.le.trans hn), hz0 hu]
        exact Complex.exp_zero
      refine F.noCross n (s - δ / 2) (s - δ / 4) h2 (h3.le.trans hn) fun u hu => ?_
      refine mem_insert_of_mem _ ⟨s - δ / 2, self_mem_Iic, ?_⟩
      rw [heta _ ⟨h1, h2.trans h3⟩, heta u ⟨h1.trans_le hu.1, hu.2.trans_lt h3⟩]
    have hql : Ray.live V (γ ω) q := rayLive_mono hq2.le hsl
    refine ⟨f q, ⟨q, ?_, ?_⟩, ?_⟩
    · rw [hrec q, if_pos hql]; exact hq0
    · rw [hrec q, if_pos hql]
    · rw [dist_comm]
      refine hball hql ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-! ### The record with stops in `[-∞, ∞]` -/

/-- The type of the piece drawn by one stop. -/
private abbrev StopValue2 := (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))

/-- The same piece with the stop forgotten as far as it is not real; the trace only asks for the
second component. -/
private def conv : StopValue2 → StopValue := Sum.map id (fun a => (a.1.toReal, a.2))

private theorem measurable_conv : Measurable conv :=
  measurable_fun_sum measurable_inl
    (measurable_inr.comp ((measurable_ereal_toReal.comp measurable_fst).prodMk measurable_snd))

private def recTrace2 (w : ℂ) (r : StopValue2) : Set ℂ := recTrace w (conv r)

private theorem recTrace2_inl (w : ℂ) (a : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) :
    recTrace2 w (.inl a) = range a.2.2 := recTrace_inl w a

private theorem recTrace2_inr (w : ℂ) (a : EReal × (ℚ → ℂ)) :
    recTrace2 w (.inr a) = rayPoints w a.2 := recTrace_inr w _

/-- The record of an interior line at a stop in `[-∞, ∞]`. -/
private def rayRec (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (t : EReal) (ω : Ω) : ℚ → ℂ :=
  if t = ⊤ then rayWhole z γ k θ ω else if t = ⊥ then 0 else rayPast z γ k θ t.toReal ω

private theorem rayRec_bot (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω) : rayRec z γ k θ ⊥ ω = 0 := by
  unfold rayRec
  rw [if_neg bot_ne_top, if_pos rfl]

private theorem rayRec_top (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω) :
    rayRec z γ k θ ⊤ ω = rayWhole z γ k θ ω := by
  unfold rayRec
  rw [if_pos rfl]

private theorem rayRec_coe (z : ℂ) (γ : Ω → Ray) (k θ t : ℝ) (ω : Ω) :
    rayRec z γ k θ (t : EReal) ω = rayPast z γ k θ t ω := by
  unfold rayRec
  rw [if_neg (EReal.coe_ne_top t), if_neg (EReal.coe_ne_bot t), EReal.toReal_coe]

variable {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {z : Fin q → ℂ} {γ : Fin q → Ω → Ray}
  {k : ℝ} {θ : Fin q → ℝ} {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞}
  {ρ : Fin N → Ω → EReal}

private theorem rec2_inr {j : Fin N} {i : Fin q} (hξ : ξ j = .inr i) (ω : Ω) :
    rec2 η ζ z γ k θ ξ σ ρ ω j = .inr (ρ j ω, rayRec (z i) (γ i) k (θ i) (ρ j ω) ω) := by
  simp only [rec2, hξ, Sum.elim_inr, rayRec]
  split_ifs <;> rfl

private theorem seen2_inr {j : Fin N} {i : Fin q} (hξ : ξ j = .inr i) (ω : Ω) :
    seen2 η z γ k θ ξ σ ρ j ω = if ρ j ω = ⊤ then rayAll (z i) (γ i) k (θ i) ω
      else if ρ j ω = ⊥ then ∅
      else closure ((Passage.ray hWin (z i) (γ i ω) k (θ i)).pos ''
        ((Passage.ray hWin (z i) (γ i ω) k (θ i)).I ∩ Iic (ρ j ω).toReal)) := by
  simp only [seen2, hξ, Sum.elim_inr]
  split_ifs <;> rfl

/-- The trace of the piece of an interior line is the closure of its recorded points. -/
private theorem closure_rec_inr {j : Fin N} {i : Fin q} (hξ : ξ j = .inr i) (ω : Ω)
    (F : RayFacts (around hWin (z i)) (z i) (γ i ω)) :
    closure (recTrace2 (z i) (rec2 η ζ z γ k θ ξ σ ρ ω j)) = seen2 η z γ k θ ξ σ ρ j ω := by
  rw [rec2_inr hξ, recTrace2_inr, seen2_inr hξ]
  dsimp only
  by_cases htop : ρ j ω = ⊤
  · rw [if_pos htop, htop, rayRec_top]
    exact closure_rayWhole (z i) (γ i) k (θ i) ω F
  rw [if_neg htop]
  by_cases hbot : ρ j ω = ⊥
  · rw [if_pos hbot, hbot, rayRec_bot]
    have e : rayPoints (z i) (0 : ℚ → ℂ) = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨_, h0, _⟩ => h0 rfl
    rw [e, closure_empty]
  rw [if_neg hbot]
  unfold rayRec
  rw [if_neg htop, if_neg hbot]
  exact closure_rayPast (z i) (γ i) k (θ i) _ ω F

/-- An interior line stopped after `-∞` meets its seed. -/
private theorem seed_mem_seen2 {j : Fin N} {i : Fin q} (hξ : ξ j = .inr i) (ω : Ω)
    (F : RayFacts (around hWin (z i)) (z i) (γ i ω)) (hbot : ρ j ω ≠ ⊥) :
    z i ∈ seen2 η z γ k θ ξ σ ρ j ω := by
  obtain ⟨hI, hpos⟩ := ray_passage (z i) (γ i ω) k (θ i)
  rw [seen2_inr hξ]
  split_ifs
  · rw [rayAll_eq, hI, hpos]
    exact closure_mono (image_mono inter_subset_left) (seed_mem_closure F (0 : ℝ))
  · rw [hI, hpos]
    exact seed_mem_closure F _

/-! ### Reading all the pieces off an open set -/

private theorem full_records_read2 (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Steps) (h : Ω → HField) (x φ : Fin p → ℝ)
    (H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ)
    (hcont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (η i ω) {t | (t : ℝ≥0∞) ≤ ζ i ω})
    (hray : ∀ i, ∀ᵐ ω ∂P, RayFacts (around hWin (z i)) (z i) (γ i ω))
    (W : TopologicalSpace.Opens ℂ) (hWc : IsCompact (closure (W : Set ℂ)))
    (hWH : closure (W : Set ℂ) ⊆ QuantumZipper.H)
    (G : HField → HField) (hGm : Measurable G)
    (hd : InteractingSLE.GFF.IsMarkovDecomposition W InteractingSLE.upperHalfPlaneOpens
      (InteractingSLE.WholeField.centredField h b.mean)
      (fun ω => G (InteractingSLE.WholeField.centredField h b.mean ω)) P)
    (n : ℕ) (hn : n ≤ N) :
    ∃ (Φ : HField → Fin N → StopValue2) (B : Set HField), Measurable Φ ∧ MeasurableSet B ∧
      ∀ᵐ ω ∂P,
        ((∀ j : Fin N, (j : ℕ) < n →
            Disjoint (seen2 η z γ k θ ξ σ ρ j ω) (closure (W : Set ℂ))) ↔
          InteractingSLE.LocalSets.markovCompl G
            (InteractingSLE.WholeField.centredField h b.mean ω) ∈ B) ∧
        (InteractingSLE.LocalSets.markovCompl G
            (InteractingSLE.WholeField.centredField h b.mean ω) ∈ B →
          ∀ j : Fin N, (j : ℕ) < n → Φ (InteractingSLE.LocalSets.markovCompl G
            (InteractingSLE.WholeField.centredField h b.mean ω)) j
              = rec2 η ζ z γ k θ ξ σ ρ ω j) := by
  obtain ⟨hk, hb, hh, hlaw, hη, hγ, -, -, -, hσζ, -, hzero, hsl, hsr⟩ := H₀
  induction n with
  | zero =>
    refine ⟨fun _ _ => .inr (0, fun _ => 0), univ, measurable_const, MeasurableSet.univ,
      Eventually.of_forall fun ω => ⟨?_, ?_⟩⟩
    · exact ⟨fun _ => mem_univ _, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    · exact fun _ j hj => absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨Φ, B, hΦ, hB, hind⟩ := ih (Nat.le_of_succ_le hn)
    set Z : Ω → HField := fun ω => InteractingSLE.LocalSets.markovCompl G
      (InteractingSLE.WholeField.centredField h b.mean ω) with hZ
    set K : Set ℂ := closure (W : Set ℂ) with hK
    set j : Fin N := ⟨n, hn⟩ with hj
    have hlt : ∀ l : Fin N, (l : ℕ) < n + 1 ↔ (l : ℕ) < n ∨ l = j := by
      intro l
      rw [Nat.lt_succ_iff_lt_or_eq, hj, Fin.ext_iff]
    have hR : ∀ᵐ ω ∂P, Z ω ∈ B →
        (fun l : {l : Fin N // l < j} => rec2 η ζ z γ k θ ξ σ ρ ω l.1) =
          (fun (v : HField) (l : {l : Fin N // l < j}) => Φ v l.1) (Z ω) := by
      filter_upwards [hind] with ω hω hZB
      funext l
      exact (hω.2 hZB l.1 l.2).symm
    have hΦ' : Measurable (fun (v : HField) (l : {l : Fin N // l < j}) => Φ v l.1) :=
      measurable_pi_iff.2 fun l => (measurable_pi_apply l.1).comp hΦ
    -- it is enough to read the new piece and the event that it misses `K`
    have finish : ∀ (F : HField → StopValue2) (C : Set HField), Measurable F → MeasurableSet C →
        (∀ᵐ ω ∂P, Z ω ∈ B →
          (Disjoint (seen2 η z γ k θ ξ σ ρ j ω) K ↔ Z ω ∈ C) ∧
          (Z ω ∈ C → F (Z ω) = rec2 η ζ z γ k θ ξ σ ρ ω j)) →
        ∃ (Φ : HField → Fin N → StopValue2) (B : Set HField), Measurable Φ ∧ MeasurableSet B ∧
          ∀ᵐ ω ∂P,
            ((∀ j : Fin N, (j : ℕ) < n + 1 → Disjoint (seen2 η z γ k θ ξ σ ρ j ω) K) ↔
              Z ω ∈ B) ∧
            (Z ω ∈ B → ∀ j : Fin N, (j : ℕ) < n + 1 →
              Φ (Z ω) j = rec2 η ζ z γ k θ ξ σ ρ ω j) := by
      intro F C hF hC hstep
      refine ⟨fun v => Function.update (Φ v) j (F v), B ∩ C,
        measurable_update'.comp (hΦ.prodMk hF), hB.inter hC, ?_⟩
      filter_upwards [hind, hstep] with ω hω hs
      have iff : (∀ l : Fin N, (l : ℕ) < n + 1 →
          Disjoint (seen2 η z γ k θ ξ σ ρ l ω) K) ↔ Z ω ∈ B ∩ C := by
        constructor
        · intro hdj
          have hZB : Z ω ∈ B := hω.1.1 fun l hl => hdj l ((hlt l).2 (Or.inl hl))
          exact ⟨hZB, (hs hZB).1.1 (hdj j ((hlt j).2 (Or.inr rfl)))⟩
        · rintro ⟨hZB, hZC⟩ l hl
          rcases (hlt l).1 hl with hl' | rfl
          · exact hω.1.2 hZB l hl'
          · exact (hs hZB).1.2 hZC
      refine ⟨iff, fun hZ' l hl => ?_⟩
      by_cases hlj : l = j
      · subst hlj
        rw [Function.update_self]
        exact (hs hZ'.1).2 hZ'.2
      · rw [Function.update_of_ne hlj]
        exact hω.2 hZ'.1 l (((hlt l).1 hl).resolve_right hlj)
    rcases hξ : ξ j with i | i
    · -- a boundary line
      obtain ⟨T, R, hT, hRm, hline⟩ := line_read P k (x i) (φ i) hk b hb h hh (η i) (ζ i) (hη i)
        b.mean (IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb) W
        (subset_closure.trans hWH) G hGm hd
      obtain ⟨d0, hd0⟩ := exists_surjective_nat ℚ≥0
      have hdense : ∀ (s : ℝ≥0∞) (y : EReal), (s : EReal) < y →
          ∃ m, s ≤ ((d0 m : ℝ≥0) : ℝ≥0∞) ∧ (((d0 m : ℝ≥0) : ℝ≥0∞) : EReal) < y := by
        intro s y hsy
        have hstop : s ≠ ⊤ := by
          rintro rfl
          exact not_top_lt hsy
        lift s to ℝ≥0 using hstop with a
        obtain ⟨r, har, hry⟩ := EReal.exists_between_coe_real
          (show ((a : ℝ) : EReal) < y from hsy)
        obtain ⟨c, hac, hcr⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 har)
        have hc0 : (0 : ℚ) ≤ c := by exact_mod_cast (a.2.trans_lt hac).le
        obtain ⟨m, hm⟩ := hd0 c.toNNRat
        have e : (((d0 m : ℝ≥0)) : ℝ) = (c : ℝ) := by
          rw [hm]
          show (((c.toNNRat : ℚ)) : ℝ) = c
          rw [Rat.coe_toNNRat c hc0]
        refine ⟨m, ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (e ▸ hac.le)), ?_⟩
        refine lt_trans ?_ hry
        show (((d0 m : ℝ≥0) : ℝ) : EReal) < (r : EReal)
        rw [e]
        exact EReal.coe_lt_coe_iff.2 hcr
      obtain ⟨S, C, hS, hC, hread⟩ := stop_read (Ω := Ω) (β := ℝ≥0∞) P
        (fun s => (s : EReal))
        (measurable_coe_ennreal_ereal.measurableEmbedding
          (fun _ _ hst => EReal.coe_ennreal_eq_coe_ennreal_iff.1 hst))
        (fun _ _ => EReal.coe_ennreal_le_coe_ennreal_iff)
        (fun m => ((d0 m : ℝ≥0) : ℝ≥0∞)) hdense (σ j) (fun t ω => linePast (η i) (ζ i) t ω)
        (fun v t => R (v, t)) (fun m => hRm.comp measurable_prodMk_right) Z
        (fun ω (l : {l : Fin N // l < j}) => rec2 η ζ z γ k θ ξ σ ρ ω l.1)
        (fun v l => Φ v l.1) hΦ' (fun v => (T v : EReal)) (measurable_coe_ennreal_ereal.comp hT)
        {v | T v = ⊤} (hT (measurableSet_singleton _)) {ω | Z ω ∈ B} hR
        (fun m => hsl j i hξ _)
        (by
          filter_upwards [hline] with ω hω _ t ht
          refine hω.2 t ?_
          rcases ht with ht | ht
          · exact (EReal.coe_ennreal_lt_coe_ennreal_iff.1 ht).le
          · exact le_top.trans (le_of_eq (show T (Z ω) = ⊤ from ht).symm))
      have hF : Measurable (fun v => (Sum.inl (S v, R (v, S v)) : StopValue2)) :=
        measurable_inl.comp (hS.prodMk (hRm.comp (measurable_id.prodMk hS)))
      refine finish _ (C ∩ {v | Clear K (recTrace2 0
          (Sum.inl (S v, R (v, S v)) : StopValue2))}) hF
        (hC.inter (measurableSet_clear_rec K 0 _ (measurable_conv.comp hF))) ?_
      filter_upwards [hread, hline, hcont i, hσζ j i hξ] with ω hr hl hc hsz hZB
      obtain ⟨hiff, hSσ⟩ := hr hZB
      have htr : seen2 η z γ k θ ξ σ ρ j ω =
          closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}) := by
        simp [seen2, lineSeen, hξ]
      have hrec : rec2 η ζ z γ k θ ξ σ ρ ω j =
          .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω) := by
        simp [rec2, hξ]
      have hclear : ∀ s : ℝ≥0∞, s = σ j ω → R (Z ω, s) = linePast (η i) (ζ i) s ω →
          (Clear K (recTrace2 0 (Sum.inl (s, R (Z ω, s)) : StopValue2)) ↔
            Disjoint (seen2 η z γ k θ ξ σ ρ j ω) K) := by
        intro s hs hRs
        rw [recTrace2_inl, clear_iff hWc, hRs, hs, closure_linePast (η i) (ζ i) ω _ hsz hc, htr]
      have hle : ((σ j ω : EReal) < (T (Z ω) : EReal) ∨ T (Z ω) = ⊤) → σ j ω ≤ T (Z ω) := by
        rintro (h1 | h1)
        · exact (EReal.coe_ennreal_lt_coe_ennreal_iff.1 h1).le
        · rw [h1]; exact le_top
      have key : Z ω ∈ C → S (Z ω) = σ j ω ∧ R (Z ω, S (Z ω)) = linePast (η i) (ζ i) (S (Z ω)) ω := by
        intro hZC
        have e := hSσ hZC
        refine ⟨e, hl.2 _ ?_⟩
        rw [e]
        exact hle (hiff.2 hZC)
      constructor
      · constructor
        · intro hdj
          have hbefore := line_before (η := η i ω) (ζ := ζ i ω) (σ := σ j ω) hsz hc
            isClosed_closure (subset_closure (s := (W : Set ℂ))) (htr ▸ hdj)
          have hcond : (σ j ω : EReal) < (T (Z ω) : EReal) ∨ T (Z ω) = ⊤ := by
            rw [show T (Z ω) = _ from hl.1]
            exact hbefore.imp (fun h1 => EReal.coe_ennreal_lt_coe_ennreal_iff.2 h1) id
          have hZC := hiff.1 hcond
          exact ⟨hZC, (hclear _ (key hZC).1 (key hZC).2).2 hdj⟩
        · rintro ⟨hZC, hcl⟩
          exact (hclear _ (key hZC).1 (key hZC).2).1 hcl
      · rintro ⟨hZC, -⟩
        show (Sum.inl (S (Z ω), R (Z ω, S (Z ω))) : StopValue2) = _
        rw [hrec, (key hZC).2, (key hZC).1]
    · -- an interior line
      obtain ⟨C0, hC0, hC0ae⟩ : ∃ C0 : Set ({l : Fin N // l < j} → StopValue2), MeasurableSet C0 ∧
          ∀ᵐ ω ∂P, ρ j ω = ⊥ ↔ (fun l : {l : Fin N // l < j} => rec2 η ζ z γ k θ ξ σ ρ ω l.1) ∈ C0 := by
        obtain ⟨E, ⟨C0, hC0, rfl⟩, h0⟩ := hzero j i hξ
        exact ⟨C0, hC0, h0⟩
      set D : Set HField := (fun (v : HField) (l : {l : Fin N // l < j}) => Φ v l.1) ⁻¹' C0 with hD
      have hDm : MeasurableSet D := hΦ' hC0
      have hbot : ∀ᵐ ω ∂P, Z ω ∈ B → (ρ j ω = ⊥ ↔ Z ω ∈ D) := by
        filter_upwards [hC0ae, hR] with ω h1 h2 hZB
        rw [h1, h2 hZB]
        rfl
      by_cases hzK : z i ∈ K
      · refine finish (fun _ => .inr (⊥, 0)) D measurable_const hDm ?_
        filter_upwards [hray i, hbot] with ω hF h1 hZB
        refine ⟨⟨fun hdj => (h1 hZB).1 ?_, fun hZD => ?_⟩, fun hZD => ?_⟩
        · by_contra hne
          exact Set.disjoint_left.1 hdj (seed_mem_seen2 hξ ω hF hne) hzK
        · rw [seen2_inr hξ, (h1 hZB).2 hZD, if_neg bot_ne_top, if_pos rfl]
          exact empty_disjoint _
        · rw [rec2_inr hξ, (h1 hZB).2 hZD, rayRec_bot]
      obtain ⟨T, L, hT, hL, hrayread⟩ := ray_read P k (θ i) hk b hb h hlaw b.mean (z i) (γ i)
        (hγ i) W (hγ i).1 hzK G hd
      obtain ⟨d1, hd1⟩ := exists_surjective_nat ℚ
      have hdense : ∀ (s y : EReal), s < y →
          ∃ m, s ≤ (((d1 m : ℚ) : ℝ) : EReal) ∧ ((((d1 m : ℚ) : ℝ)) : EReal) < y := by
        intro s y hsy
        obtain ⟨r, hsr', hry⟩ := EReal.exists_between_coe_real hsy
        obtain ⟨r', hrr, hry'⟩ := EReal.exists_between_coe_real hry
        obtain ⟨c, hrc, hcr⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hrr)
        obtain ⟨m, hm⟩ := hd1 c
        refine ⟨m, ?_, ?_⟩
        · rw [hm]
          exact hsr'.le.trans (EReal.coe_le_coe_iff.2 hrc.le)
        · rw [hm]
          exact (EReal.coe_lt_coe_iff.2 hcr).trans hry'
      set mn : EReal → ℚ → ℝ := fun t c => if t = ⊤ then (c : ℝ) else min (c : ℝ) t.toReal with hmn
      set πv : HField → EReal → (ℚ → ℂ) := fun v t =>
        if t = ⊥ then 0 else fun c => if ((mn t c : ℝ) : EReal) < T v then L v (mn t c) else 0
        with hπv
      have hπvm : ∀ F : HField → EReal, Measurable F → Measurable fun v => πv v (F v) := by
        intro F hFm
        refine Measurable.ite (hFm (measurableSet_singleton ⊥)) measurable_const
          (measurable_pi_iff.2 fun c => ?_)
        have hm : Measurable fun v => mn (F v) c :=
          Measurable.ite (hFm (measurableSet_singleton ⊤)) measurable_const
            (measurable_const.min (measurable_ereal_toReal.comp hFm))
        exact Measurable.ite (measurableSet_lt (measurable_coe_real_ereal.comp hm) hT)
          (hL.comp (measurable_id.prodMk hm)) measurable_const
      set A : Set HField := {v | Clear K {y | ∃ c : ℚ, (((c : ℝ)) : EReal) < T v ∧
        y = Complex.exp (L v c) + z i}} with hA
      have hAm : MeasurableSet A :=
        measurableSet_clear K (fun (c : ℚ) v => (((c : ℝ)) : EReal) < T v)
          (fun c v => Complex.exp (L v c) + z i)
          (fun c => measurableSet_lt measurable_const hT)
          (fun c => (Complex.measurable_exp.comp
            (hL.comp (measurable_id.prodMk measurable_const))).add_const _)
      have hreading : ∀ᵐ ω ∂P, Z ω ∈ {v | v ∈ B} → ∀ t : EReal,
          (t < T (Z ω) ∨ Z ω ∈ A) → πv (Z ω) t = rayRec (z i) (γ i) k (θ i) t ω := by
        filter_upwards [hrayread, hray i] with ω hω hF _ t ht
        set V := around hWin (z i) with hV
        by_cases htbot : t = ⊥
        · rw [htbot, rayRec_bot]
          exact if_pos rfl
        have hπ : πv (Z ω) t =
            fun c => if ((mn t c : ℝ) : EReal) < T (Z ω) then L (Z ω) (mn t c) else 0 :=
          if_neg htbot
        rw [hπ]
        by_cases httop : t = ⊤
        · have hZA : Z ω ∈ A := ht.resolve_left (by rw [httop]; exact not_top_lt)
          have key := (whole_of_read (hF := hF) hWc (hω.1) (hω.2)).2 hZA
          rw [httop, rayRec_top]
          funext c
          have hw : rayWhole (z i) (γ i) k (θ i) ω c =
              if Ray.live V (γ i ω) c then Ray.logPath V (γ i ω) c else 0 := by
            unfold rayWhole
            rw [(ray_passage (z i) (γ i ω) k (θ i)).1]
            rfl
          have em : mn ⊤ c = (c : ℝ) := if_pos rfl
          rw [hw, em]
          have hiff := key (c : ℝ)
          by_cases hlv : Ray.live V (γ i ω) c
          · rw [if_pos (hiff.1 hlv), if_pos hlv, (hω.1 _ (hiff.1 hlv)).2]
          · rw [if_neg (fun h => hlv (hiff.2 h)), if_neg hlv]
        lift t to ℝ using ⟨httop, htbot⟩ with t
        rw [rayRec_coe]
        have em : ∀ c : ℚ, mn (t : EReal) c = min (c : ℝ) t := fun c => by
          show (if (t : EReal) = ⊤ then (c : ℝ) else min (c : ℝ) (t : EReal).toReal) = _
          rw [if_neg (EReal.coe_ne_top t), EReal.toReal_coe]
        have hpast : ∀ c : ℚ, rayPast (z i) (γ i) k (θ i) t ω c =
            if Ray.live V (γ i ω) (min (c : ℝ) t) then
              Ray.logPath V (γ i ω) (min (c : ℝ) t) else 0 := by
          intro c
          show (if min (c : ℝ) t ∈ (Passage.ray hWin (z i) (γ i ω) k (θ i)).I then _ else _) = _
          rw [(ray_passage (z i) (γ i ω) k (θ i)).1]
          rfl
        have same : (∀ s : ℝ, s ≤ t → Ray.live V (γ i ω) s → (s : EReal) < T (Z ω)) →
            (∀ s : ℝ, s ≤ t → (s : EReal) < T (Z ω) → Ray.live V (γ i ω) s) →
            (fun c => if ((mn (t : EReal) c : ℝ) : EReal) < T (Z ω) then L (Z ω) (mn (t : EReal) c)
              else 0) = rayPast (z i) (γ i) k (θ i) t ω := by
          intro h1 h2
          funext c
          rw [hpast c, em c]
          have hm : min (c : ℝ) t ≤ t := min_le_right _ _
          by_cases hlv : Ray.live V (γ i ω) (min (c : ℝ) t)
          · have h3 := h1 _ hm hlv
            rw [if_pos h3, if_pos hlv, (hω.1 _ h3).2]
          · rw [if_neg (fun h3 => hlv (h2 _ hm h3)), if_neg hlv]
        by_cases htT : (t : EReal) < T (Z ω)
        · have h3 : ∀ s : ℝ, s ≤ t → (s : EReal) < T (Z ω) := fun s hs =>
            (EReal.coe_le_coe_iff.2 hs).trans_lt htT
          exact same (fun s hs _ => h3 s hs) (fun s hs _ => (hω.1 s (h3 s hs)).1)
        have hZA : Z ω ∈ A := ht.resolve_left htT
        refine same (fun s _ hlv => ?_) (fun s _ hs => (hω.1 s hs).1)
        by_contra hc
        obtain ⟨τ, hτ, hτl, hτW⟩ := hω.2 s (not_lt.1 hc) hlv
        refine Set.disjoint_left.1 ((clear_iff hWc _).1 hZA) ?_ hτW
        have hfc : ContinuousOn (fun u => Complex.exp (Ray.logPath V (γ i ω) u) + z i)
            {u | Ray.live V (γ i ω) u} :=
          (Complex.continuous_exp.comp_continuousOn hF.cont).add continuousOn_const
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hfc τ hτl) ε hε
        obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show τ - δ < τ by linarith)
        have hcT : ((c : ℝ) : EReal) < T (Z ω) := by
          rw [show T (Z ω) = (τ : EReal) from hτ.symm]
          exact EReal.coe_lt_coe_iff.2 hc2
        refine ⟨_, ⟨c, hcT, rfl⟩, ?_⟩
        rw [dist_comm, ← (hω.1 c hcT).2]
        refine hball (rayLive_mono hc2.le hτl) ?_
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      have hK : ∀ m : ℕ, Known P (observed fun ω =>
          ((fun l : {l : Fin N // l < j} => rec2 η ζ z γ k θ ξ σ ρ ω l.1),
            rayRec (z i) (γ i) k (θ i) (((d1 m : ℚ) : ℝ) : EReal) ω))
          {ω | ρ j ω ≤ (((d1 m : ℚ) : ℝ) : EReal)} := by
        intro m
        simp only [rayRec_coe]
        exact hsr j i hξ _
      obtain ⟨S, C, hS, hC, hread⟩ := stop_read (Ω := Ω) (β := EReal) P
        id MeasurableEmbedding.id (fun _ _ => Iff.rfl)
        (fun m => (((d1 m : ℚ) : ℝ) : EReal)) hdense (ρ j)
        (fun t ω => rayRec (z i) (γ i) k (θ i) t ω)
        πv (fun m => hπvm _ measurable_const) Z
        (fun ω (l : {l : Fin N // l < j}) => rec2 η ζ z γ k θ ξ σ ρ ω l.1)
        (fun v l => Φ v l.1) hΦ' T hT A hAm {ω | Z ω ∈ B} hR hK hreading
      set F : HField → StopValue2 := fun v =>
        if v ∈ D then .inr (⊥, 0) else .inr (S v, πv v (S v)) with hFdef
      have hF : Measurable F :=
        Measurable.ite hDm measurable_const (measurable_inr.comp (hS.prodMk (hπvm S hS)))
      refine finish F ((D ∪ C) ∩ {v | Clear K (recTrace2 (z i) (F v))}) hF
        ((hDm.union hC).inter (measurableSet_clear_rec K (z i) _ (measurable_conv.comp hF))) ?_
      filter_upwards [hread, hreading, hrayread, hray i, hbot] with ω hr hrd hω hF h1 hZB
      obtain ⟨hiff, hSρ⟩ := hr hZB
      have hcl : Clear K (recTrace2 (z i) (rec2 η ζ z γ k θ ξ σ ρ ω j)) ↔
          Disjoint (seen2 η z γ k θ ξ σ ρ j ω) K := by
        rw [clear_iff hWc, closure_rec_inr hξ ω hF]
      by_cases hρ : ρ j ω = ⊥
      · have hZD := (h1 hZB).1 hρ
        have e : F (Z ω) = rec2 η ζ z γ k θ ξ σ ρ ω j := by
          rw [rec2_inr hξ, hρ, rayRec_bot]
          exact if_pos hZD
        have hdj : Disjoint (seen2 η z γ k θ ξ σ ρ j ω) K := by
          rw [seen2_inr hξ, hρ, if_neg bot_ne_top, if_pos rfl]
          exact empty_disjoint _
        refine ⟨⟨fun _ => ⟨Or.inl hZD, ?_⟩, fun _ => hdj⟩, fun _ => e⟩
        show Clear K (recTrace2 (z i) (F (Z ω)))
        rw [e]
        exact hcl.2 hdj
      have hZD : Z ω ∉ D := fun h => hρ ((h1 hZB).2 h)
      have eF : Z ω ∈ C → F (Z ω) = rec2 η ζ z γ k θ ξ σ ρ ω j := by
        intro hZC
        have e := hSρ hZC
        rw [rec2_inr hξ]
        refine (if_neg hZD).trans (congrArg Sum.inr ?_)
        rw [e]
        exact congrArg (Prod.mk _) (hrd hZB _ (hiff.2 hZC))
      constructor
      · constructor
        · intro hdj
          have hcond : id (ρ j ω) < T (Z ω) ∨ Z ω ∈ A := by
            by_cases h2 : ρ j ω < T (Z ω)
            · exact Or.inl h2
            refine Or.inr ((clear_iff hWc _).2 (hdj.mono_left ?_))
            refine closure_minimal ?_ (by
              rw [← closure_rec_inr hξ ω hF]
              exact isClosed_closure)
            rintro y ⟨c, hcT, rfl⟩
            obtain ⟨hl, he⟩ := hω.1 c hcT
            obtain ⟨hI, hpos⟩ := ray_passage (z i) (γ i ω) k (θ i)
            have hcρ : ((c : ℝ) : EReal) < ρ j ω := hcT.trans_le (not_lt.1 h2)
            rw [seen2_inr hξ]
            split_ifs with htop
            · rw [rayAll_eq, hI, hpos, ← he]
              exact subset_closure ⟨c, hl, rfl⟩
            · rw [hI, hpos, ← he]
              refine subset_closure ⟨c, ⟨hl, ?_⟩, rfl⟩
              have h3 := EReal.toReal_le_toReal hcρ.le (EReal.coe_ne_bot _) htop
              rwa [EReal.toReal_coe] at h3
          have hZC := hiff.1 hcond
          refine ⟨Or.inr hZC, ?_⟩
          show Clear K (recTrace2 (z i) (F (Z ω)))
          rw [eF hZC]
          exact hcl.2 hdj
        · rintro ⟨hZC, hc⟩
          have hZC' := hZC.resolve_left hZD
          have hc' : Clear K (recTrace2 (z i) (F (Z ω))) := hc
          rw [eF hZC'] at hc'
          exact hcl.1 hc'
      · rintro ⟨hZC, -⟩
        exact eF (hZC.resolve_left hZD)

/-- **The law of the field given the record and the mean**, version 3. -/
theorem full2_law_holds {b : Steps} {h : Ω → HField} {x φ : Fin p → ℝ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ) :
    AEMeasurable (rec2 η ζ z γ k θ ξ σ ρ) P ∧ ∃ M : Ω → HField, AEMeasurable M P ∧
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest2 η z γ k θ ξ σ ρ ω)) ∧
      GreenGiven P (readSigma P (fun ω => (rec2 η ζ z γ k θ ξ σ ρ ω, M ω))) h M
        (rest2 η z γ k θ ξ σ ρ) := by
  have hk := H₀.hk
  have hb := H₀.hb
  have hh := H₀.hh
  have hη := H₀.hη
  have hγ := H₀.hγ
  have hσζ := H₀.hζ
  have hu := IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb
  set h₀ : Ω → HField := InteractingSLE.WholeField.centredField h b.mean with hh₀
  have hz : LQGMetric.IsZeroBoundaryGFF InteractingSLE.upperHalfPlaneOpens h₀ P :=
    InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu
  have hh₀m : Measurable h₀ := hz.measurable
  have hcont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (η i ω) {t | (t : ℝ≥0∞) ≤ ζ i ω} := by
    intro i
    obtain ⟨_, _, W, _, _, _, _, _, htr⟩ := hη i
    filter_upwards [htr] with ω hω
    have h1 := hω.2.1.add (continuousOn_const (c := (x i : ℂ)))
    exact h1.congr fun t _ => by simp
  have hray : ∀ i, ∀ᵐ ω ∂P, RayFacts (around hWin (z i)) (z i) (γ i ω) := fun i =>
    ae_rayFacts P k (θ i) hk b hb h (z i) (γ i) (hγ i)
  -- Markov maps of the open subsets of the half plane
  have hmk : ∀ V : TopologicalSpace.Opens ℂ, (V : Set ℂ) ⊆ QuantumZipper.H →
      ∃ GV : HField → HField, Measurable GV ∧ InteractingSLE.GFF.IsMarkovDecomposition V
        InteractingSLE.upperHalfPlaneOpens h₀ (fun ω => GV (h₀ ω)) P := fun V hV => by
    obtain ⟨GV, hGVm, hGV⟩ := InteractingSLE.GFF.exists_markovMap_upperHalfPlane hV
    exact ⟨GV, hGVm, hGV hz⟩
  have read : ∀ (W : TopologicalSpace.Opens ℂ), IsCompact (closure (W : Set ℂ)) →
      closure (W : Set ℂ) ⊆ QuantumZipper.H → ∀ GW : HField → HField, Measurable GW →
      InteractingSLE.GFF.IsMarkovDecomposition W InteractingSLE.upperHalfPlaneOpens h₀
        (fun ω => GW (h₀ ω)) P →
      ∃ (Φ : HField → Rec2 N) (B : Set HField), Measurable Φ ∧ MeasurableSet B ∧
        ∀ᵐ ω ∂P,
          ((∀ j, Disjoint (seen2 η z γ k θ ξ σ ρ j ω) (closure (W : Set ℂ))) ↔
            InteractingSLE.LocalSets.markovCompl GW (h₀ ω) ∈ B) ∧
          (InteractingSLE.LocalSets.markovCompl GW (h₀ ω) ∈ B →
            Φ (InteractingSLE.LocalSets.markovCompl GW (h₀ ω))
              = rec2 η ζ z γ k θ ξ σ ρ ω) := by
    intro W hWc hWH GW hGWm hGW
    obtain ⟨Φ, B, hΦ, hB, hr⟩ := full_records_read2 P b h x φ H₀ hcont hray W hWc hWH GW hGWm hGW N
      le_rfl
    refine ⟨Φ, B, hΦ, hB, hr.mono fun ω hω => ⟨?_, fun hZ => funext fun j => hω.2 hZ j j.2⟩⟩
    exact ⟨fun hdj => hω.1.1 fun j _ => hdj j, fun hZ j => hω.1.2 hZ j j.2⟩
  -- the record is a measurable function of the field
  obtain ⟨R', hR'm, hR'e⟩ : ∃ R' : Ω → Rec2 N,
      Measurable[MeasurableSpace.comap h₀ inferInstance] R' ∧
        ∀ᵐ ω ∂P, R' ω = rec2 η ζ z γ k θ ξ σ ρ ω := by
    have h0 : ((⊥ : TopologicalSpace.Opens ℂ) : Set ℂ) ⊆ QuantumZipper.H := by simp
    have h0c : closure ((⊥ : TopologicalSpace.Opens ℂ) : Set ℂ) = ∅ := by simp
    obtain ⟨G0, hG0m, hG0⟩ := hmk ⊥ h0
    obtain ⟨Φ, B, hΦ, -, hr⟩ := read ⊥ (h0c ▸ isCompact_empty) (h0c ▸ empty_subset _) G0 hG0m hG0
    refine ⟨fun ω => Φ (InteractingSLE.LocalSets.markovCompl G0 (h₀ ω)), ?_, ?_⟩
    · exact (hΦ.comp (InteractingSLE.LocalSets.measurable_markovCompl hG0m)).comp
        (comap_measurable h₀)
    · filter_upwards [hr] with ω hω
      refine hω.2 (hω.1.1 fun j => ?_)
      rw [h0c]
      exact disjoint_empty _
  have hR'M : Measurable R' := hR'm.mono hh₀m.comap_le le_rfl
  have hAE : AEMeasurable (rec2 η ζ z γ k θ ξ σ ρ) P :=
    ⟨R', hR'M, hR'e.mono fun _ h => h.symm⟩
  refine ⟨hAE, ?_⟩
  set c : Fin N → ℂ := seedOf z ξ with hc
  -- the traces are recovered from the record
  have htrace : ∀ᵐ ω ∂P, ∀ j, seen2 η z γ k θ ξ σ ρ j ω = closure (recTrace2 (c j) (R' ω j)) := by
    have h1 : ∀ j, ∀ᵐ ω ∂P, seen2 η z γ k θ ξ σ ρ j ω =
        closure (recTrace2 (c j) (rec2 η ζ z γ k θ ξ σ ρ ω j)) := by
      intro j
      rcases hξ : ξ j with i | i
      · filter_upwards [hcont i, hσζ j i hξ] with ω hc hsz
        have e : rec2 η ζ z γ k θ ξ σ ρ ω j =
            .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω) := by simp [rec2, hξ]
        rw [e, recTrace2_inl, closure_linePast (η i) (ζ i) ω _ hsz hc]
        simp [seen2, lineSeen, hξ]
      · filter_upwards [hray i] with ω hF
        have ew : c j = z i := by simp [hc, seedOf, hξ]
        rw [ew, closure_rec_inr hξ ω hF]
    filter_upwards [ae_all_iff.2 h1, hR'e] with ω h1 h2 j
    rw [h1 j, h2]
  set S : (Rec2 N) → Set ℂ := fun y => ⋃ j, closure (recTrace2 (c j) (y j)) with hS
  have hSc : ∀ y, IsClosed (S y) := fun y => isClosed_iUnion_of_finite fun j => isClosed_closure
  set A : Ω → Set ℂ := fun ω => H ∩ S (R' ω) with hA
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have hsets : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O} := by
    intro O hO _
    have e : {y | Disjoint (S y) O} =
        ⋂ j, ⋂ i, {y : Rec2 N | recGuard i (conv (y j)) → recPt (c j) i (conv (y j)) ∉ O} := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter, hS, disjoint_iUnion_left]
      refine forall_congr' fun j => ?_
      rw [show Disjoint (closure (recTrace2 (c j) (y j))) O ↔ Disjoint (recTrace2 (c j) (y j)) O from
        ⟨fun h => h.mono_left subset_closure, fun h => h.closure_left hO⟩, Set.disjoint_left]
      constructor
      · exact fun h i hi => h ⟨i, hi, rfl⟩
      · rintro h _ ⟨i, hi, rfl⟩
        exact h i hi
    rw [e]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    have h1 : MeasurableSet {y : Rec2 N | recGuard i (conv (y j))} :=
      (measurable_conv.comp (measurable_pi_apply j)) (measurableSet_recGuard i)
    have h2 : MeasurableSet {y : Rec2 N | recPt (c j) i (conv (y j)) ∈ O} :=
      ((measurable_recPt (c j) i).comp (measurable_conv.comp (measurable_pi_apply j))) hO.measurableSet
    have e2 : {y : Rec2 N | recGuard i (conv (y j)) → recPt (c j) i (conv (y j)) ∉ O} =
        {y | recGuard i (conv (y j))}ᶜ ∪ {y | recPt (c j) i (conv (y j)) ∈ O}ᶜ := by
      ext y
      exact imp_iff_not_or
    rw [e2]
    exact h1.compl.union h2.compl
  have hAm : @Measurable _ _ _ InteractingSLE.hittingSigma A := by
    refine measurable_generateFrom ?_
    rintro _ ⟨O, hO, hOH, rfl⟩
    have e : A ⁻¹' {B | (B ∩ O).Nonempty} = (R' ⁻¹' {y | Disjoint (S y) O})ᶜ := by
      ext ω
      show (H ∩ S (R' ω) ∩ O).Nonempty ↔ ¬ Disjoint (S (R' ω)) O
      have e2 : H ∩ S (R' ω) ∩ O = S (R' ω) ∩ O := by
        ext y
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hOH h.2, h.1⟩, h.2⟩⟩
      rw [Set.not_disjoint_iff_nonempty_inter, e2]
    rw [e]
    exact (hR'M (hsets O hO hOH)).compl
  have hloc : InteractingSLE.WholeField.IsHistoryAvoidanceLocal
      (IGBlueprint.readSigma P R') A h₀ P := by
    intro U G hUH hG hd F hF
    obtain ⟨hFm, Bf, hBf, hFe⟩ := IGBlueprint.Lib.N22_1Fin.mem_readSigma.1 hF
    have hUc : (U : Set ℂ)ᶜ.Nonempty := ⟨0, fun h0 => by
      have h1 := hUH h0
      simp [QuantumZipper.H] at h1⟩
    set Wm : ℕ → TopologicalSpace.Opens ℂ :=
      InteractingSLE.Theorem14.GW4Fix.CLoc.exhaustOpen U with hWm
    have hWc : ∀ m, IsCompact (closure (Wm m : Set ℂ)) :=
      InteractingSLE.Theorem14.GW4Fix.CLoc.isCompact_closure_exhaustOpen U
    have hWU : ∀ m, closure (Wm m : Set ℂ) ⊆ U :=
      InteractingSLE.Theorem14.GW4Fix.CLoc.closure_exhaustOpen_subset_U U
    have hWH : ∀ m, closure (Wm m : Set ℂ) ⊆ QuantumZipper.H := fun m => (hWU m).trans hUH
    choose GW hGWm hGW using fun m => hmk (Wm m) (subset_closure.trans (hWH m))
    choose Φ B hΦ hB hr using fun m => read (Wm m) (hWc m) (hWH m) (GW m) (hGWm m) (hGW m)
    set Z : ℕ → Ω → HField := fun m ω => InteractingSLE.LocalSets.markovCompl (GW m) (h₀ ω) with hZ
    set Sm : ℕ → Set Ω := fun m => Z m ⁻¹' (B m ∩ Φ m ⁻¹' Bf) with hSm
    have hZm : ∀ m, Measurable (Z m) := fun m =>
      (InteractingSLE.LocalSets.measurable_markovCompl (hGWm m)).comp hh₀m
    have hSmm : ∀ m, MeasurableSet (Sm m) := fun m => hZm m ((hB m).inter (hΦ m hBf))
    have hfacm : ∀ m, InteractingSLE.Theorem14.GW4Fix.CLoc.Fac P h₀ (GW m) (Sm m) := by
      intro m
      refine ⟨(B m ∩ Φ m ⁻¹' Bf).indicator (fun _ => (1 : ℝ)),
        measurable_const.indicator ((hB m).inter (hΦ m hBf)), ?_⟩
      have h1 : StronglyMeasurable[MeasurableSpace.comap h₀ inferInstance]
          ((Sm m).indicator (fun _ : Ω => (1 : ℝ))) := by
        refine stronglyMeasurable_const.indicator ?_
        have h2 : Measurable[MeasurableSpace.comap h₀ inferInstance] (Z m) :=
          (InteractingSLE.LocalSets.measurable_markovCompl (hGWm m)).comp (comap_measurable h₀)
        exact h2 ((hB m).inter (hΦ m hBf))
      rw [condExp_of_stronglyMeasurable hh₀m.comap_le h1
        ((integrable_const (1 : ℝ)).indicator (hSmm m))]
      exact Eventually.of_forall fun ω => rfl
    -- the events given by the exhaustion
    have hSmE : ∀ m, ∀ᵐ ω ∂P, ω ∈ Sm m ↔
        (∀ j, Disjoint (seen2 η z γ k θ ξ σ ρ j ω) (closure (Wm m : Set ℂ))) ∧
          (rec2 η ζ z γ k θ ξ σ ρ ω) ∈ Bf := by
      intro m
      filter_upwards [hr m] with ω hω
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨hω.1.2 h1, ?_⟩
        have h3 := hω.2 h1
        rw [← h3]
        exact h2
      · rintro ⟨h1, h2⟩
        have h3 := hω.1.1 h1
        refine ⟨h3, ?_⟩
        show Φ m _ ∈ Bf
        rw [hω.2 h3]
        exact h2
    set Sa : ℕ → Set Ω := fun m => ⋂ l ∈ Iic m, Sm l with hSa
    have hSam : ∀ m, MeasurableSet (Sa m) := fun m =>
      MeasurableSet.biInter (finite_Iic m).countable fun l _ => hSmm l
    have hSaanti : Antitone Sa := fun a c hac =>
      biInter_subset_biInter_left (Iic_subset_Iic.2 hac)
    have hSaSm : ∀ m, Sm m =ᵐ[P] Sa m := by
      intro m
      refine eventuallyEq_set.2 ?_
      filter_upwards [ae_all_iff.2 hSmE] with ω hω
      constructor
      · intro hm
        refine mem_iInter₂.2 fun l hl => (hω l).2 ⟨fun j => ?_, ((hω m).1 hm).2⟩
        exact (((hω m).1 hm).1 j).mono_right (closure_mono
          (InteractingSLE.Theorem14.GW4Fix.CLoc.monotone_exhaustOpen U hl))
      · exact fun hm => mem_iInter₂.1 hm m self_mem_Iic
    have hfaca : ∀ m, InteractingSLE.Theorem14.GW4Fix.CLoc.Fac P h₀ (GW m) (Sa m) := fun m =>
      fac_congr (hSaSm m) (hfacm m)
    set Sinf : Set Ω := ⋂ m, Sa m with hSinf
    have hfacinf : ∀ m, InteractingSLE.Theorem14.GW4Fix.CLoc.Fac P h₀ (GW m) Sinf := by
      intro m
      have e : Sinf = ⋂ l, Sa (m + l) := by
        refine Subset.antisymm (subset_iInter fun l => iInter_subset _ _) (subset_iInter fun l => ?_)
        exact (iInter_subset _ l).trans (hSaanti (Nat.le_add_left l m))
      rw [e]
      refine InteractingSLE.Theorem14.GW4Fix.CLoc.Fac.iInter hh₀m (hGWm m) (hGW m)
        (fun l => hSam _) (fun a c hac => hSaanti (Nat.add_le_add_left hac m)) fun l => ?_
      exact InteractingSLE.Theorem14.GW4Fix.CLoc.Fac.mono_open hh₀m
        (InteractingSLE.Theorem14.GW4Fix.CLoc.monotone_exhaustOpen U (Nat.le_add_right m l))
        (show Wm (m + l) ≤ InteractingSLE.upperHalfPlaneOpens from
          subset_closure.trans (hWH (m + l)))
        (hGW m) (hGW (m + l)) (hfaca (m + l))
    have hfac : InteractingSLE.Theorem14.GW4Fix.CLoc.Fac P h₀ G Sinf :=
      InteractingSLE.Theorem14.GW4Fix.CLoc.fac_of_exhaust hz
        (show U ≤ InteractingSLE.upperHalfPlaneOpens from hUH) hG hd
        (InteractingSLE.Theorem14.GW4Fix.CLoc.monotone_exhaustOpen U) hWc hWH
        (fun K hK hKU =>
          InteractingSLE.Theorem14.GW4Fix.CLoc.exists_subset_exhaustOpen U hUc hK hKU)
        hGW hfacinf
    refine fac_congr ?_ hfac
    refine eventuallyEq_set.2 ?_
    filter_upwards [ae_all_iff.2 hSmE, ae_all_iff.2 (fun m => eventuallyEq_set.1 (hSaSm m)),
      hFe, hR'e, htrace] with ω h1 h2 h3 h4 h5
    have hU : (∀ m j, Disjoint (seen2 η z γ k θ ξ σ ρ j ω) (closure (Wm m : Set ℂ))) ↔
        Disjoint (A ω) U := by
      have hAU : Disjoint (A ω) U ↔ ∀ j, Disjoint (seen2 η z γ k θ ξ σ ρ j ω) U := by
        have e : A ω = H ∩ ⋃ j, seen2 η z γ k θ ξ σ ρ j ω := by
          show H ∩ ⋃ j, closure (recTrace2 (c j) (R' ω j)) = _
          exact congrArg _ (iUnion_congr fun j => (h5 j).symm)
        rw [e, ← disjoint_iUnion_left, Set.disjoint_left, Set.disjoint_left]
        exact ⟨fun h a ha haU => h ⟨hUH haU, ha⟩ haU, fun h a ha haU => h ha.2 haU⟩
      rw [hAU]
      constructor
      · intro hdj j
        refine Set.disjoint_right.2 fun y hyU hy => ?_
        obtain ⟨m, hm⟩ := InteractingSLE.Theorem14.GW4Fix.CLoc.exists_subset_exhaustOpen U hUc
          (isCompact_singleton (x := y)) (singleton_subset_iff.2 hyU)
        exact Set.disjoint_left.1 (hdj m j) hy (subset_closure (hm (mem_singleton y)))
      · exact fun hdj m j => (hdj j).mono_right (hWU m)
    have hRF : ω ∈ F ↔ (rec2 η ζ z γ k θ ξ σ ρ ω) ∈ Bf := by
      rw [h3, h4]
    show ω ∈ Sinf ↔ Disjoint (A ω) U ∧ ω ∈ F
    rw [hRF, ← hU, hSinf, mem_iInter]
    constructor
    · intro hm
      have h6 : ∀ m, _ := fun m => (h1 m).1 ((h2 m).2 (hm m))
      exact ⟨fun m => (h6 m).1, (h6 0).2⟩
    · rintro ⟨h6, h7⟩ m
      exact (h2 m).1 ((h1 m).2 ⟨h6 m, h7⟩)
  have hreg : (fun ω => h ω - regular hWin b.mean) = h₀ := by
    funext ω
    refine DFunLike.ext _ _ fun ψ => ?_
    have hc : ContinuousOn b.mean (points hWin) := fun y hy =>
      (hu.1 y hy).1.continuousAt.continuousWithinAt
    rw [hh₀, InteractingSLE.WholeField.centredField_apply h hu.1, sub_apply,
      IGBlueprint.Lib.N25_2.regular_apply (hc.locallyIntegrableOn hHo.measurableSet)]
  have hm : IGBlueprint.Lib.N43_5Fin.Mean b.mean := ⟨hu.1, hu.2.1⟩
  obtain ⟨M, hMm, hMh, hMg⟩ := green_of_history (Ω := Ω) (P := P) hm h (hreg.symm ▸ hz) R'
    hR'M.aemeasurable S A (fun ω => inter_subset_left) hsets hAm
    (Eventually.of_forall fun ω => ⟨by rw [hA]; exact sdiff_self_inter,
      hHo.sdiff (hSc _)⟩)
    (hreg.symm ▸ hloc)
  have hrest : ∀ᵐ ω ∂P, H \ S (R' ω) = rest2 η z γ k θ ξ σ ρ ω := by
    filter_upwards [htrace] with ω hω
    show H \ ⋃ j, closure (recTrace2 (c j) (R' ω j)) = H \ ⋃ j, seen2 η z γ k θ ξ σ ρ j ω
    exact congrArg _ (iUnion_congr fun j => (hω j).symm)
  refine ⟨M, hMm.aemeasurable, ?_, ?_⟩
  · filter_upwards [hMh, hrest] with ω h1 h2
    rwa [h2] at h1
  have hsig : IGBlueprint.readSigma P (fun ω => (R' ω, M ω)) =
      IGBlueprint.readSigma P
        (fun ω => (rec2 η ζ z γ k θ ξ σ ρ ω, M ω)) :=
    IGBlueprint.Lib.N22_1Fin.readSigma_congr
      (hR'e.mono fun ω h => show (R' ω, M ω) = _ by rw [h])
  rw [hsig] at hMg
  exact IGBlueprint.Lib.N26_1Fin.greenGiven_congr hMg (Eventually.of_forall fun _ => rfl) hrest

end IGBlueprint.PrintedIV
