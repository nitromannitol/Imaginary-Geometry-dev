import IGBlueprint.Lib.N29_1DeckCrossBound
import IGBlueprint.Lib.N29_1StationaryCount

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- Stationarity modulo separate deck translations suffices to exclude crossings
when the relative deck shift is sublinear in probability. -/
theorem ae_no_deck_transition_window {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (hT : MeasurePreserving T P P)
    {f b : Ω → ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᵐ ω ∂P, ProperLine (f ω)) (hb : ∀ᵐ ω ∂P, Continuous (b ω))
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q)
    (hbm : ∀ q : ℚ, Measurable fun ω => b ω q)
    (hno : ∀ᵐ ω ∂P, ∀ i : ℤ, ∃ e : Side, ∀ u v, u < v →
      b ω u ∈ e.opp.select (upSet (deck i ∘ f ω)) (downSet (deck i ∘ f ω)) →
      b ω v ∈ e.select (upSet (deck i ∘ f ω)) (downSet (deck i ∘ f ω)) → False)
    (R : ℕ → Ω → ℤ) (hRm : ∀ n, Measurable (R n))
    (htrans : ∀ n : ℕ, ∀ᵐ ω ∂P, ∃ w : ℂ, ∃ a d : ℤ, R n ω = a-d ∧
      (∀ t, f ((T^[n]) ω) t = deck a (f ω (t+n*c)+w)) ∧
      (∀ t, b ((T^[n]) ω) t = deck d (b ω (t+n*c)+w)))
    (hsub : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ =>
      P {x | ε*n ≤ |(R n x : ℝ)|}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ¬ AnyDeckTransition (f ω) (b ω) 0 c := by
  classical
  obtain ⟨K,hKm,hK⟩ := exists_measurable_extreme_bound hfm (by simpa using hbm 0)
  choose E hEm hE using fun e : Side => exists_measurable_deckTransition hfm hbm e 0 c
  let A := E .left ∪ E .right
  have hA : MeasurableSet A := (hEm _).union (hEm _)
  have hAtest (ω : Ω) (hfw : ProperLine (f ω)) (hbw : Continuous (b ω)) :
      ω ∈ A ↔ AnyDeckTransition (f ω) (b ω) 0 c := by
    constructor
    · intro h
      exact h.elim (fun hh => ⟨.left,(hE _ _ hfw hbw).1 hh⟩)
        (fun hh => ⟨.right,(hE _ _ hfw hbw).1 hh⟩)
    · rintro ⟨e,he⟩
      cases e
      · exact Or.inl ((hE _ _ hfw hbw).2 he)
      · exact Or.inr ((hE _ _ hfw hbw).2 he)
  have hf' : ∀ n : ℕ, ∀ᵐ ω ∂P, ProperLine (f ((T^[n]) ω)) := by
    intro n
    apply ae_of_ae_map (hT.iterate n).measurable.aemeasurable (p := fun ω => ProperLine (f ω))
    rwa [(hT.iterate n).map_eq]
  have hb' : ∀ n : ℕ, ∀ᵐ ω ∂P, Continuous (b ((T^[n]) ω)) := by
    intro n
    apply ae_of_ae_map (hT.iterate n).measurable.aemeasurable (p := fun ω => Continuous (b ω))
    rwa [(hT.iterate n).map_eq]
  have hAn (n : ℕ) : ∀ᵐ ω ∂P, (T^[n]) ω ∈ A ↔
      AnyDeckTransition (f ω) (b ω) (n*c) ((n+1)*c) := by
    filter_upwards [hf,hf' n,hb' n,htrans n] with ω hfw hfT hbT ⟨w,a,d,hR,hF,hB⟩
    rw [hAtest _ hfT hbT]
    unfold AnyDeckTransition
    constructor
    · rintro ⟨e,h⟩
      have hh := (deckTransition_shift hfw hfT w a d (n*c) hF hB e 0 c).1 h
      refine ⟨e,?_⟩
      simpa only [zero_add,add_mul,one_mul,add_comm c] using hh
    · rintro ⟨e,h⟩
      refine ⟨e,(deckTransition_shift hfw hfT w a d (n*c) hF hB e 0 c).2 ?_⟩
      simpa only [zero_add,add_mul,one_mul,add_comm c] using h
  have hall := ae_all_iff.2 hAn
  have hcount (n : ℕ) : ∀ᵐ ω ∂P,
      (letI := Classical.propDecidable;
        ((Finset.range n).filter fun j => (T^[j]) ω ∈ A).card) ≤
        2*(K ω+K ((T^[n]) ω)+(R n ω).natAbs)+1 := by
    filter_upwards [hall,hno,hf,hf' n,htrans n] with ω hAnw hn hfw hfT ⟨w,a,d,hR,hF,hB⟩
    have hK₀ := hK ω hfw
    have hK₁ := hK ((T^[n]) ω) hfT
    obtain ⟨hl,hh⟩ := extreme_bound_shift hfw hfT w a d (n*c) hF hB hK₀ hK₁
    calc
      _ = (letI := Classical.propDecidable;
          ((Finset.range n).filter fun j : ℕ => AnyDeckTransition (f ω) (b ω) ((j : ℝ)*c) (((j : ℝ)+1)*c)).card) := by
        apply congrArg Finset.card
        ext j
        simp only [Finset.mem_filter]
        exact and_congr_right fun _ => hAnw j
      _ ≤ _ := by rw [hR]; exact deck_cross_count_le hc n hn hl hh
  have hzero := stationary_count_zero hT hA hKm hRm hsub hcount
  have hnA : ∀ᵐ ω ∂P, ω ∉ A := by simpa [ae_iff] using hzero
  filter_upwards [hf,hb,hnA] with ω hfw hbw h
  exact fun he => h ((hAtest ω hfw hbw).2 he)

/-- Under the per-deck direction restrictions and no run-along, the preceding
zero-count argument forces the second line to remain on one closed side of
every deck of the first line. -/
theorem ae_all_decks_closed_sides_of_sublinear {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (hT : MeasurePreserving T P P)
    {f b : Ω → ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᵐ ω ∂P, ProperLine (f ω)) (hb : ∀ᵐ ω ∂P, Continuous (b ω))
    (hfm : ∀ t : ℝ, Measurable fun ω => f ω t)
    (hbm : ∀ t : ℝ, Measurable fun ω => b ω t)
    (harc : ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ u v, u < v → ¬ b ω '' Icc u v ⊆ range (deck i ∘ f ω))
    (hno : ∀ᵐ ω ∂P, ∀ i : ℤ, ∃ e : Side, ∀ u v, u < v →
      b ω u ∈ e.opp.select (upSet (deck i ∘ f ω)) (downSet (deck i ∘ f ω)) →
      b ω v ∈ e.select (upSet (deck i ∘ f ω)) (downSet (deck i ∘ f ω)) → False)
    (R : ℕ → Ω → ℤ) (hRm : ∀ n, Measurable (R n))
    (htrans : ∀ n : ℕ, ∀ᵐ ω ∂P, ∃ w : ℂ, ∃ a d : ℤ, R n ω = a-d ∧
      (∀ t, f ((T^[n]) ω) t = deck a (f ω (t+n*c)+w)) ∧
      (∀ t, b ((T^[n]) ω) t = deck d (b ω (t+n*c)+w)))
    (hsub : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ =>
      P {x | ε*n ≤ |(R n x : ℝ)|}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, range (b ω) ⊆ closure (upSet (deck i ∘ f ω)) ∨
      range (b ω) ⊆ closure (downSet (deck i ∘ f ω)) := by
  have hwindow (q : ℚ) : ∀ᵐ ω ∂P, ¬ AnyDeckTransition (f ω) (b ω) q (q+c) := by
    let F := fun ω t => f ω (t+(q : ℝ))
    let B := fun ω t => b ω (t+(q : ℝ))
    have hF : ∀ᵐ ω ∂P, ProperLine (F ω) := by
      filter_upwards [hf] with ω h
      exact ⟨h.cont.comp (continuous_id.add continuous_const),fun u v he => add_right_cancel (h.inj he),
        h.lo.comp (tendsto_atBot_add_const_right _ _ tendsto_id),h.hi.comp (tendsto_atTop_add_const_right _ _ tendsto_id)⟩
    have hB : ∀ᵐ ω ∂P, Continuous (B ω) := hb.mono fun _ h => h.comp (continuous_id.add continuous_const)
    have hnt : ∀ᵐ ω ∂P, ∀ i : ℤ, ∃ e : Side, ∀ u v, u < v →
      B ω u ∈ e.opp.select (upSet (deck i ∘ F ω)) (downSet (deck i ∘ F ω)) →
      B ω v ∈ e.select (upSet (deck i ∘ F ω)) (downSet (deck i ∘ F ω)) → False := by
      filter_upwards [hf,hF,hno] with ω hfw hFw hn i
      obtain ⟨e,he⟩ := hn i
      refine ⟨e,fun u v huv hu hv => ?_⟩
      have h1 := deck_side_shift (f := f ω) (b := b ω) (F := F ω) (B := B ω) hfw hFw 0 0 0 q (fun t => by simp [F,deck]) (fun t => by simp [B,deck]) i u
      have h2 := deck_side_shift (f := f ω) (b := b ω) (F := F ω) (B := B ω) hfw hFw 0 0 0 q (fun t => by simp [F,deck]) (fun t => by simp [B,deck]) i v
      simp only [add_zero,sub_zero] at h1 h2
      refine he (u+(q : ℝ)) (v+(q : ℝ)) (by linarith) ?_ ?_
      · cases e <;> exact (by first | exact h1.1.mp hu | exact h1.2.mp hu)
      · cases e <;> exact (by first | exact h2.1.mp hv | exact h2.2.mp hv)
    have htrans' (n : ℕ) : ∀ᵐ ω ∂P, ∃ w : ℂ, ∃ a d : ℤ, R n ω = a-d ∧
      (∀ t, F ((T^[n]) ω) t = deck a (F ω (t+n*c)+w)) ∧
      (∀ t, B ((T^[n]) ω) t = deck d (B ω (t+n*c)+w)) := by
      filter_upwards [htrans n] with ω ⟨w,a,d,hr,hf',hb'⟩
      exact ⟨w,a,d,hr,fun t => by dsimp [F]; rw [hf']; ring_nf,
        fun t => by dsimp [B]; rw [hb']; ring_nf⟩
    have hh := ae_no_deck_transition_window hT hc hF hB
      (fun r => hfm (r+q)) (fun r => hbm (r+q)) hnt R hRm htrans' hsub
    filter_upwards [hh,hf,hF] with ω hn hfw hFw he
    apply hn
    obtain ⟨e,he⟩ := he
    refine ⟨e,(deckTransition_shift (f := f ω) (b := b ω) (F := F ω) (B := B ω) hfw hFw 0 0 0 q (fun t => by simp [F,deck])
      (fun t => by simp [B,deck]) e 0 c).2 ?_⟩
    simpa only [zero_add,add_comm c] using he
  have hh := ae_all_iff.2 hwindow
  filter_upwards [hf,hb,harc,hh] with ω hfw hbw har hw i
  apply oneSided_of_no_switch (properLine_deck hfw i) hbw (har i)
  · intro t hsw
    have hc2 : 0 < c/3 := by positivity
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t-c/3 < t-c/4 by linarith)
    obtain ⟨u,hu,hsu⟩ := (hsw.1.and_eventually (Ioo_mem_nhdsLT (show (q : ℝ) < t by linarith))).exists
    obtain ⟨v,hv,hsv⟩ := (hsw.2.and_eventually (Ioo_mem_nhdsGT (show t < (q : ℝ)+c by linarith))).exists
    exact hw q ⟨.left,i,u,v,hsu.1,hsu.2.trans hsv.1,hsv.2,hu,hv⟩
  · intro t hsw
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t-c/3 < t-c/4 by linarith)
    obtain ⟨u,hu,hsu⟩ := (hsw.1.and_eventually (Ioo_mem_nhdsLT (show (q : ℝ) < t by linarith))).exists
    obtain ⟨v,hv,hsv⟩ := (hsw.2.and_eventually (Ioo_mem_nhdsGT (show t < (q : ℝ)+c by linarith))).exists
    exact hw q ⟨.right,i,u,v,hsu.1,hsu.2.trans hsv.1,hsv.2,hu,hv⟩

end IGBlueprint.Lib.N29_1
