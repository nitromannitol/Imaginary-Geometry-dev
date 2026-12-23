import IGBlueprint.Lib.Stm27_3
import IGBlueprint.Lib.N27_5FinFam
import IGBlueprint.Lib.N27_5FinPairs
import IGBlueprint.Lib.N29_2Reindex
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.S27ArrivalData

/-!
# Node 27.5: the facts about two lists of ordinary rays

`Two`: one family over the zero-boundary field of `V` which consists of two dense lists with one angle
each. `Two.ae_help`: every ray of a list has short helpers in its list. `Two.ae_first`, `Two.ae_pers`:
the rule at first contacts and persistence for all pairs. All from the frozen 27.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric


namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- The frozen statement of node 27.3. -/
def Frozen27_3 : Prop := IGBlueprint.Lib.Stm.n27_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- An injectively selected subfamily is a family. -/
theorem ordinary_precomp {ι κ : Type} {b : Background} {k : ℝ} {P : Measure Ω} {z : ι → ℂ} {θ : ι → ℝ}
    {h : Ω → Fld b.U} {γ : Ω → ι → Ray} (hg : OrdinaryFamily b k P z θ h γ) (π : κ → ι)
    (hπ : Function.Injective π) : OrdinaryFamily b k P (z ∘ π) (θ ∘ π) h (fun x i => γ x (π i)) :=
  ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, fun i => hg.2.2.2.2.1 (π i),
    N29_2.independentOver_precomp_map hg.2.2.2.2.2 π hπ (fun _ => id) fun _ => measurable_id⟩

/-- A dense list stays dense without one of its points. -/
theorem dense_skip {U : Window} {z : ℕ → ℂ} (hz : denseList U z) (j : ℕ) :
    denseList U (fun i => z (if i < j then i else i + 1)) := by
  refine ⟨?_, fun w hw => ?_⟩
  · rintro _ ⟨i, rfl⟩; exact hz.1 ⟨_, rfl⟩
  · rw [_root_.mem_closure_iff]
    intro G hG hwG
    have h1 : (G ∩ points U ∩ {z j}ᶜ).Nonempty := by
      have h2 : G ∩ points U ∈ 𝓝 w := (hG.inter U.isOpen).mem_nhds ⟨hwG, hw⟩
      have h3 : ∃ᶠ x in 𝓝 w, x ∈ ({z j}ᶜ : Set ℂ) := by
        by_cases e : w = z j
        · subst e
          exact frequently_mem_iff_neBot.2 (inferInstanceAs (𝓝[≠] (z j)).NeBot)
        · exact (show ∀ᶠ x in 𝓝 w, x ∈ ({z j}ᶜ : Set ℂ) from isOpen_compl_singleton.mem_nhds e).frequently
      obtain ⟨x, hx, hx'⟩ := (h3.and_eventually h2).exists
      exact ⟨x, hx', hx⟩
    obtain ⟨x, hx, hxj⟩ := h1
    obtain ⟨y, hy, ⟨i, rfl⟩⟩ := _root_.mem_closure_iff.1 (hz.2 hx.2) _ ((hG.inter U.isOpen).inter
      isOpen_compl_singleton) ⟨hx, hxj⟩
    have hij : i ≠ j := fun e => hy.2 (e ▸ rfl)
    rcases lt_or_gt_of_ne hij with h4 | h4
    · exact ⟨z i, hy.1.1, i, by simp [h4]⟩
    · refine ⟨z i, hy.1.1, i - 1, ?_⟩
      have : ¬ i - 1 < j := by omega
      simp only [this, ite_false]
      congr 1; omega

variable {k : ℝ} {V : Window} {Λ : Measure Ω} {z : ℕ → ℂ} {θ : ℕ → ℝ} {g : Ω → Fld V} {δ : Ω → ℕ → Ray}

/-- The `i`-th passage of a family over `V`. -/
def psg (V : Window) (z : ℕ → ℂ) (θ : ℕ → ℝ) (k : ℝ) (γ : ℕ → Ray) (i : ℕ) : Passage :=
  Passage.ray V (z i) (γ i) k (θ i)

theorem ae_fine_all (hF : OrdinaryFamily (.proper V 0) k Λ z θ g δ) :
    ∀ᵐ x ∂Λ, ∀ i, Fine (around V (z i)) (δ x i) :=
  ae_all_iff.2 fun i => ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hF.1)
    (show (Seed.flow k 0 0).q < 4 from hF.1.2) hF.2.1 (hF.2.2.2.2.1 i)

/-- **Helpers for every ray of a dense list with one angle.** -/
theorem ae_help (h273 : Frozen27_3) (hF : OrdinaryFamily (.proper V 0) k Λ z θ g δ) (π : ℕ → ℕ)
    (hπ : Function.Injective π) {φ : ℝ} (hφ : ∀ i, θ (π i) = φ) (hd : denseList V (z ∘ π)) :
    ∀ᵐ x ∂Λ, ∀ j α β, Help (psg V z θ k (δ x) (π j)) (fun i => psg V z θ k (δ x) (π i)) k α β := by
  have key : ∀ j, ∀ᵐ x ∂Λ, ∀ r u v, r < u → u < v → (psg V z θ k (δ x) (π j)).freshInterval r v →
      ∀ O ∈ 𝓝 ((psg V z θ k (δ x) (π j)).pos r), ∃ i,
        (psg V z θ k (δ x) (π j)).confinedHelper (psg V z θ k (δ x) (π i)) k r u v O := by
    intro j
    let σ : ℕ → ℕ := fun n => Nat.casesOn n j fun i => if i < j then i else i + 1
    have hσ : Function.Injective σ := by
      intro m n h
      rcases m with - | m <;> rcases n with - | n
      · rfl
      · have h' : j = if n < j then n else n + 1 := h
        split_ifs at h' <;> omega
      · have h' : (if m < j then m else m + 1) = j := h
        split_ifs at h' <;> omega
      · have h' : (if m < j then m else m + 1) = if n < j then n else n + 1 := h
        split_ifs at h' <;> omega
    have h1 := ordinary_precomp hF (π ∘ σ) (hπ.comp hσ)
    have h2 : θ ∘ (π ∘ σ) = fun _ => φ := funext fun i => hφ _
    rw [h2] at h1
    have h3 := (h273 k hF.1).1 (.proper V 0) Λ (z ∘ (π ∘ σ)) φ g (fun x i => δ x ((π ∘ σ) i)) h1
      (dense_skip hd j)
    filter_upwards [h3] with x hx
    intro r u v hru huv hf O hO
    have e : (fun i => Passage.ray (Background.proper V 0).U ((z ∘ (π ∘ σ)) i) (δ x ((π ∘ σ) i)) k φ) =
        fun i => psg V z θ k (δ x) (π (σ i)) := funext fun i => by unfold psg; rw [hφ]; rfl
    rw [e] at hx
    obtain ⟨i, -, h4⟩ := hx r u v hru huv hf O hO
    exact ⟨σ i, h4⟩
  filter_upwards [ae_all_iff.2 key, ae_fine_all hF] with x hx hf j α β
  exact help_of_confined ((hf _).isPath) (fun i => (hf _).isPath)
    (fun i => by show -(θ (π i)) * _ - _ = -(θ (π j)) * _ - _; rw [hφ, hφ])
    fun r u v _ _ => hx j r u v

/-- **The rule at first contacts and persistence**, for one pair. -/
theorem ae_pair (h273 : Frozen27_3) (hF : OrdinaryFamily (.proper V 0) k Λ z θ g δ) {i j : ℕ} (hij : i ≠ j) :
    ∀ᵐ x ∂Λ, (∀ T s t, (psg V z θ k (δ x) i).firstAt (psg V z θ k (δ x) j) T s t →
        (psg V z θ k (δ x) i).rule (psg V z θ k (δ x) j) k s t) ∧
      ∀ s t, (psg V z θ k (δ x) i).freshAt (psg V z θ k (δ x) j) s t →
        (psg V z θ k (δ x) i).matchedIn (psg V z θ k (δ x) j) k s t →
          (psg V z θ k (δ x) i).matchedOut (psg V z θ k (δ x) j) k s t := by
  have h1 := ordinary_precomp hF (![i, j]) (by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all)
  have h2 := (h273 k hF.1).2 (.proper V 0) Λ (z ∘ ![i, j]) (θ ∘ ![i, j]) g (fun x a => δ x (![i, j] a)) h1
  filter_upwards [h2] with x hx
  exact hx

end IGBlueprint.Lib.N27_5Fin
