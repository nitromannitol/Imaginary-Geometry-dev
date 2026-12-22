import IGBlueprint.Lib.N27_3FinCut
import IGBlueprint.Lib.N27_3FinOrdB
import IGBlueprint.Lib.N27_3K12

/-!
# Node 27.3: realized cuts of two ordinary rays

`bddCuts`: two ordinary rays which are cut in one bounded region of the list are almost surely read as the two
lines of one gate, with a field in a given typical set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N27_3K1 (Dom)
open IGBlueprint.Lib.N27_5Fin (Cut Lead regions regions_open regions_compl)
open IGBlueprint.Lib.N28_2Fin (Fine)

/-- **Realized cuts of two ordinary rays in bounded regions.** -/
theorem bddCuts {k : ℝ} (hk : flowing k) {T : GatePair → Set HField} (hT : Typical k T) : BddCuts k T := by
  intro Ω _ U m P z θ h γ hp hF D hD hDb hDU s₀ s₁ t₀ t₁
  set S₀ : Fin 2 → ℝ := ![(s₀ : ℝ), t₀] with hS₀
  set S₁ : Fin 2 → ℝ := ![(s₁ : ℝ), t₁] with hS₁
  have hsam := fun i => hF.2.2.2.2.1 i
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around U (z i)) (γ x i) :=
    ae_all_iff.2 fun i => N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hF.1)
      (show (Seed.flow k 0 0).q < 4 from hF.1.2) hF.2.1 (hsam i)
  have hnew : ∀ᵐ x ∂P, ∀ (n : ℕ) (i : Fin 2), S₀ i ≤ (γ x i n).exitTime (exhauster (around U (z i)) n) →
      New (γ x i n) (S₀ i) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    obtain ⟨Ψ, _, h1⟩ := stage_facts hk hp (hsam i) n (S₀ i)
    exact h1.mono fun x hx => hx.2.2.2.1
  have hcut : ∀ e : Side, ∀ᵐ x ∂P, ∀ (n : ℕ) (q : ℚ × ℚ),
      let r : Fin 2 → Rcd := fun i => (S₀ i, (γ x i n).absolute (S₀ i))
      (∀ i, S₀ i < S₁ i) → (∀ i, S₁ i ≤ Ray.endTime (around U (z i)) (γ x i) n) →
        (∀ i, ∀ w ∈ closure D, w - z i ∈ points (exhauster (around U (z i)) n)) →
        (∀ i, InjOn (γ x i n).η (Icc (S₀ i) (S₁ i))) → Ported D z r (rq q) →
        (∀ i, ∀ u ∈ Ioc (S₀ i) (S₁ i), (γ x i n).η u + z i ∈ chamber D z r (rq q)) →
        ∃ (c : Fin 2 → ℤ) (C : GateChart) (h₀ : HField), h₀ ∈ T (gte k e.sign θ c) ∧ Sound D C ∧
          coordField C.cap C.map C.arg (chi k) (h x) = restrictField C.cap h₀ ∧
          ∀ i, ∃ τ, Lead k C (Passage.ray U (z i) (γ x i) k (θ i))
            (boundaryPassage k (ang θ c i) ((gte k e.sign θ c).steps.line k (rts e.sign i) (ang θ c i) h₀)) τ
            (S₀ i) (S₁ i) (c i) := by
    intro e
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
    obtain ⟨Φ, t, a, -, h1⟩ := chart_cut hk hp hF (regions_open hD) hDb (regions_compl hD) hDU n S₀ (rq q)
      (s := e.sign) (by cases e <;> simp [Side.sign])
    filter_upwards [h1 T hT] with x hx
    intro r a1 a2 a3 a4 a5 a6
    obtain ⟨c, Ob, h₀, b1, b2, b3, b4⟩ := hx S₁ a1 a2 a3 a4 a5 a6
    exact ⟨c, _, h₀, b1, b2, b3, b4⟩
  filter_upwards [hfine, hnew, hcut .left, hcut .right] with x h1 h2 h3 h4
  intro A hfr O hOU hDO e
  have h01 : ∀ i, S₀ i < S₁ i := Fin.forall_fin_two.2 ⟨hfr.lt, hfr.lt'⟩
  obtain ⟨n, hn, hDn⟩ := N27_3K12.exists_stage (k := k) (θ := θ) h1 hDb hDU (S₁ := S₁)
    (Fin.forall_fin_two.2 ⟨hfr.mem, hfr.mem'⟩)
  have hN : ∀ i, New (γ x i n) (S₀ i) := fun i => h2 n i ((h01 i).le.trans (hn i))
  obtain ⟨q, hP, harc⟩ := N27_3K12.ported_of_frm (k := k) (θ := θ) h1 (regions_open hD) hDU (S₀ := S₀) (S₁ := S₁)
    hfr hn (fun i => (h1 i).walks.geo n) hN
  have hinjA : ∀ i, InjOn (A i).pos (Icc (S₀ i) (S₁ i)) := Fin.forall_fin_two.2 ⟨hfr.inj, hfr.inj'⟩
  have hinj : ∀ i, InjOn (γ x i n).η (Icc (S₀ i) (S₁ i)) := fun i u hu v hv he => by
    refine hinjA i hu hv ?_
    rw [show (A i).pos u = _ from N27_3K12.pos_read (h1 i) (hu.2.trans (hn i)),
      show (A i).pos v = _ from N27_3K12.pos_read (h1 i) (hv.2.trans (hn i)), he]
  have hx := (show ∀ e : Side, _ from fun e => by
    cases e
    · exact h3 n q h01 hn hDn hinj hP harc
    · exact h4 n q h01 hn hDn hinj hP harc : ∀ e : Side, ∃ (c : Fin 2 → ℤ) (C : GateChart) (h₀ : HField),
        h₀ ∈ T (gte k e.sign θ c) ∧ Sound D C ∧
          coordField C.cap C.map C.arg (chi k) (h x) = restrictField C.cap h₀ ∧
          ∀ i, ∃ τ, Lead k C (Passage.ray U (z i) (γ x i) k (θ i))
            (boundaryPassage k (ang θ c i) ((gte k e.sign θ c).steps.line k (rts e.sign i) (ang θ c i) h₀)) τ
            (S₀ i) (S₁ i) (c i)) e
  obtain ⟨c, C, h₀, b1, b2, b3, b4⟩ := hx
  have hs : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
  obtain ⟨τ, hτ⟩ := b4 0
  obtain ⟨σ, hσ⟩ := b4 1
  refine ⟨gte k e.sign θ c, h₀, C, τ, σ, c 0, c 1, gte_valid hs θ c, ?_, b1, ?_, ⟨b2.inj, b2.diff.continuousOn, b2.pair⟩,
    ?_, hτ, hσ⟩
  · show 0 < e.sign * (e.sign - 0)
    rcases hs with h | h <;> rw [h] <;> norm_num
  · refine ⟨b2.cap, b2.conn, b2.diff.mono b2.cap, b2.inj.mono b2.cap, fun u hu => hDO (b2.maps (b2.cap hu)),
      ⟨b2.lift.1.mono b2.cap, fun u hu => b2.lift.2 u (b2.cap hu)⟩,
      ⟨b2.pair.1.mono fun w hw => ⟨b2.cap hw.1, b2.cap hw.2.1, hw.2.2⟩,
        fun u hu v hv => b2.pair.2 u (b2.cap hu) v (b2.cap hv)⟩, fun u hu => b2.diag u (b2.cap hu)⟩
  · rw [coord_restr hOU b2.cap b2.diff b2.inj (fun u hu => hDO (b2.maps hu)) b2.lift, b3]

end IGBlueprint.Lib.N27_3Fin
