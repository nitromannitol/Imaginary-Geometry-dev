import IGBlueprint.Lib.N40_1FinSeq

/-!
# Node 40.1: tips of programs of constant times

For converging states and a finite list of constant times: almost surely, if all cuts of the limit are at
interior tips, then its last tip is a limit of last tips of the approximating states.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N30_2Rec

/-! ### Countably many neighbourhoods of the marks -/

/-- The index of a finite union of basic open sets. -/
abbrev Ix : Type := Finset (countableBasis ℂ)

instance : Countable Ix := by
  have : Countable (countableBasis ℂ) := (countable_countableBasis ℂ).to_subtype
  infer_instance

open scoped Classical in
/-- The union, if its complement is not empty. -/
def Us (j : Ix) : Set ℂ := if (⋃ b ∈ j, (b : Set ℂ))ᶜ.Nonempty then ⋃ b ∈ j, (b : Set ℂ) else ∅

theorem isOpen_Us (j : Ix) : IsOpen (Us j) := by
  unfold Us
  split_ifs
  · exact isOpen_biUnion fun b _ => isOpen_of_mem_countableBasis b.2
  · exact isOpen_empty

theorem compl_Us (j : Ix) : (Us j)ᶜ.Nonempty := by
  unfold Us
  split_ifs with h
  · exact h
  · simp

/-- Finitely many points off a compact set. -/
theorem exists_Us {K : Set ℂ} (hK : IsClosed K) (hne : K.Nonempty) {ι : Type} [Fintype ι] {f : ι → ℂ}
    (hf : ∀ i, f i ∉ K) : ∃ j, (∀ i, f i ∈ Us j) ∧ Us j ⊆ Kᶜ := by
  classical
  have h1 : ∀ i, ∃ b : countableBasis ℂ, f i ∈ (b : Set ℂ) ∧ (b : Set ℂ) ⊆ Kᶜ := fun i => by
    obtain ⟨b, hb, h2, h3⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open (hf i) hK.isOpen_compl
    exact ⟨⟨b, hb⟩, h2, h3⟩
  choose b hb1 hb2 using h1
  have h2 : ⋃ c ∈ Finset.univ.image b, (c : Set ℂ) ⊆ Kᶜ := by
    refine iUnion₂_subset fun c hc => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact hb2 i
  have h3 : (⋃ c ∈ Finset.univ.image b, (c : Set ℂ))ᶜ.Nonempty := hne.mono (subset_compl_comm.1 h2)
  refine ⟨Finset.univ.image b, fun i => ?_, ?_⟩
  · unfold Us
    rw [ite_eq_left h3]
    exact mem_iUnion₂.2 ⟨b i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hb1 i⟩
  · unfold Us
    rw [ite_eq_left h3]
    exact h2

variable {k δ θ : ℝ} {ρ : Side → List ℝ}

theorem entry_wd (x : Mks) (s : Side) (i : Fin (ρ s).length) :
    ((i : ℕ) + 1 < ((wd δ ρ x).atSide s).length) ∧ (entry ((wd δ ρ x).atSide s) (i + 1)).1 = x s i := by
  cases s <;> simp [wd, mk1, Word.atSide, Side.select, entry]

/-- A neighbourhood of the marks which the strand avoids up to `q`. -/
theorem exists_loc {p : Mks × HField} {q : ℝ≥0} (h : Ok (wd δ ρ p.1) (str k δ ρ p))
    (hx : ∀ s, ∀ i : Fin (ρ s).length, p.1 s i ≠ 0) (hq : (q : ℝ≥0∞) < (str k δ ρ p).life)
    (him : 0 < ((str k δ ρ p).η q).im) : ∃ j, 0 < loc k δ ρ (Us j) q (Avh (Us j) q) p := by
  set a := str k δ ρ p with ha
  have hK : IsCompact (a.η '' Icc 0 q) := isCompact_Icc.image h.reg.cont
  obtain ⟨j, h1, h2⟩ := exists_Us (ι := Fin (ρ .left).length ⊕ Fin (ρ .right).length)
    (f := Sum.elim (fun i => ((p.1 .left i : ℝ) : ℂ)) fun i => ((p.1 .right i : ℝ) : ℂ)) hK.isClosed
    ((nonempty_Icc.2 bot_le).image _) (by
      have h3 : ∀ s, ∀ i : Fin (ρ s).length, ((p.1 s i : ℝ) : ℂ) ∉ a.η '' Icc 0 q := by
        rintro s i ⟨t, ht, he⟩
        obtain ⟨e1, e2⟩ := entry_wd (δ := δ) p.1 s i
        refine h.off s _ e1 (by rw [e2]; exact hx s i) t
          (lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht.2) hq) ?_
        rw [e2]; exact he
      rintro (i | i)
      · exact h3 .left i
      · exact h3 .right i)
  refine ⟨j, loc_pos_iff.2 ⟨cU_pos (isOpen_Us j) (compl_Us j) fun s i => ?_,
    (mem_Alv_Avh (isOpen_Us j) h.reg.cont).2 ⟨hq, fun s hs hs' => h2 hs' ⟨s, ⟨bot_le, hs⟩, rfl⟩, him⟩⟩⟩
  cases s
  · exact h1 (.inl i)
  · exact h1 (.inr i)

/-! ### Lists of constant times -/

/-- All cuts are at interior tips. -/
def av (k : ℝ) : ℝ → (Side → List ℝ) → ℝ → ℝ≥0 → List (ℝ × ℝ≥0) → Mks × HField → Prop
  | δ, ρ, _, q, [], p => (q : ℝ≥0∞) < (str k δ ρ p).life ∧ 0 < ((str k δ ρ p).η q).im
  | δ, ρ, θ, q, (θ', q') :: l, p => ((q : ℝ≥0∞) < (str k δ ρ p).life ∧ 0 < ((str k δ ρ p).η q).im) ∧
      av k ((θ' - θ) * chi k / lam k) (sh δ ρ) θ' q' l (nx k δ ρ q p, ng k δ ρ q (θ' - θ) p)

/-- The last tip. -/
def tp (k : ℝ) : ℝ → (Side → List ℝ) → ℝ → ℝ≥0 → List (ℝ × ℝ≥0) → Mks × HField → (ℂ → ℂ) → ℂ
  | δ, ρ, _, q, [], p, G => G ((str k δ ρ p).η q)
  | δ, ρ, θ, q, (θ', q') :: l, p, G => tp k ((θ' - θ) * chi k / lam k) (sh δ ρ) θ' q' l
      (nx k δ ρ q p, ng k δ ρ q (θ' - θ) p) (G ∘ (str k δ ρ p).unzip q)

/-- Consecutive angles are close. -/
def sm (k : ℝ) : ℝ → List (ℝ × ℝ≥0) → Prop
  | _, [] => True
  | θ, (θ', _) :: l => |(θ' - θ) * chi k / lam k| < 2 ∧ sm k θ' l

theorem av_head {q : ℝ≥0} {l : List (ℝ × ℝ≥0)} {p : Mks × HField} (h : av k δ ρ θ q l p) :
    (q : ℝ≥0∞) < (str k δ ρ p).life ∧ 0 < ((str k δ ρ p).η q).im := by
  cases l with
  | nil => exact h
  | cons i l => exact h.1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h₀ : Ω → HField}

theorem RS.ok.cover {S : RS Ω} (h : S.ok P h₀ k δ ρ θ) (hk : flowing k) (hδ : |δ| < 2) (q : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 < S.κ ω → (q : ℝ≥0∞) < (S.st k δ ρ ω).life → 0 < ((S.st k δ ρ ω).η q).im →
      ∀ c, ∃ j, 0 < (S.next k δ ρ (Us j) q c).κ ω := by
  filter_upwards [h.inp.ae_ok hk hδ, h.inp.ord] with ω h1 h2 hpos hq him c
  obtain ⟨j, hj⟩ := exists_loc (p := (S.x ω, S.g ω)) (h1 hpos) (h2 hpos).2 hq him
  exact ⟨j, mul_pos hpos hj⟩

/-- **Approximation of the last tip.** -/
theorem approx (hk : flowing k) (l : List (ℝ × ℝ≥0)) : ∀ (q : ℝ≥0) (δ : ℝ) (ρ : Side → List ℝ) (θ : ℝ)
    (S : RS Ω) (Sn : ℕ → RS Ω), |δ| < 2 → sm k θ l → Sq P h₀ k δ ρ θ S Sn →
    ∀ᵐ ω ∂P, 0 < S.κ ω → av k δ ρ θ q l (S.x ω, S.g ω) → ∀ ε > 0, ∃ n, 0 < (Sn n).κ ω ∧
      av k δ ρ θ q l ((Sn n).x ω, (Sn n).g ω) ∧
      dist (tp k δ ρ θ q l ((Sn n).x ω, (Sn n).g ω) ((Sn n).G ω))
        (tp k δ ρ θ q l (S.x ω, S.g ω) (S.G ω)) < ε := by
  induction l with
  | nil =>
    intro q δ ρ θ S Sn hδ _ hS
    choose ns hns h1 h2 using fun j : Ix => hS.next hk hδ (isOpen_Us j) (compl_Us j) q
    filter_upwards [hS.ok0.cover hk hδ q, ae_all_iff.2 h2, ae_all_iff.2 fun j => (h1 j θ).ck,
      ae_all_iff.2 fun n => (hS.okn n).inp.ae_reg hk hδ] with ω c1 c2 c3 c4 hpos ha ε hε
    obtain ⟨j, hj⟩ := c1 hpos ha.1 ha.2 0
    have h3 := (c3 j).eventually (lt_mem_nhds (a := (0 : ℝ)) hj)
    obtain ⟨n, hn1, hn2⟩ := (h3.and (Metric.tendsto_nhds.1 (c2 j hj) ε hε)).exists
    obtain ⟨a1, -, -, a4, a5⟩ := RS.next_pos (k := k) (isOpen_Us j) (c4 _) hn1
    exact ⟨ns j n, a1, ⟨a4, a5⟩, hn2⟩
  | cons i l ih =>
    obtain ⟨θ', q'⟩ := i
    intro q δ ρ θ S Sn hδ hs hS
    choose ns hns h1 h2 using fun j : Ix => hS.next hk hδ (isOpen_Us j) (compl_Us j) q
    have h3 := fun j => ih q' _ _ _ _ _ hs.1 hs.2 (h1 j θ')
    filter_upwards [hS.ok0.cover hk hδ q, ae_all_iff.2 h3,
      ae_all_iff.2 fun n => (hS.okn n).inp.ae_reg hk hδ] with ω c1 c2 c4 hpos ha ε hε
    obtain ⟨j, hj⟩ := c1 hpos ha.1.1 ha.1.2 (θ' - θ)
    obtain ⟨n, hn1, hn2, hn3⟩ := c2 j hj ha.2 ε hε
    obtain ⟨a1, -, -, a4, a5⟩ := RS.next_pos (k := k) (isOpen_Us j) (c4 _) hn1
    exact ⟨ns j n, a1, ⟨⟨a4, a5⟩, hn2⟩, hn3⟩

end IGBlueprint.Lib.N40_1Fin
