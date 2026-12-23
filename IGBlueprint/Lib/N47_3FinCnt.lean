import IGBlueprint.Lib.N47_3FinCon

/-!
# Node 47.3, `ContStep`: the last step
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (clean clean_valid clean_jump arc_run arc_image)

local notation "𝕀" => unitInterval

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {p : HitProgram} {d : Candidate} {C : Set Sample} {z : ℕ → ℂ} {g : HField}

/-- The path of the program is the image of the path in the common half-plane. -/
theorem disc_path (hc : Case D K w u p) (hd : d.valid K w) (hF : Fine K w u p D d g) {ω : HField} {b : Steps}
    (h : Prg (dual K) C b (root d) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) ω) :
    ∃ N, (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).ended (after (PV p D d u) (d.slit K w g).log) ∧
      p.path D K w u g d = (hpth (dual K) (root d) (PV p D d u) (d.slit K w g) N).map (roundOut u) := by
  obtain ⟨N, hN, hend⟩ := hF.outcome (by linarith [hc.hK]) hc hd
  refine ⟨N, hend, ?_⟩
  unfold HitProgram.path
  rw [hN]
  unfold hpth way
  rw [N17_2Chart.map_map compact_chalf compact_chalf (h.sub N) h.emb_cont h.emb_maps (roundOut_cont hc.hu)]
  congr 1
  show d.place u ∘ _ = _
  rw [place_eq u hd.1 hd.2.1]; rfl

/-- What is used of the path of one candidate. -/
structure Shown (Z P : Curve) (u : ℂ) (A : Set Sph) (σ : ℝ → ℝ) : Prop where
  simple : P.Simple
  sub : P.trace ⊆ closure half
  seen : Seen P Z (roundOut u) σ
  image : Z.Simple
  first : ∀ t ∈ 𝕀, (Z.part 0 (σ t)).trace ⊆ disc \ A → ∀ x ∈ Icc 0 t, roundOut u (P.run x) ∉ A ∧ P.run x ≠ pole

theorem shown (hu : u ∈ H) {Z P : Curve} {A : Set Sph} (hP : P.Simple) (hs : P.trace ⊆ closure half) (hZ : Z = P.map (roundOut u)) :
    ∃ σ, Shown Z P u A σ := by
  obtain ⟨σ, hσ⟩ := exists_seen ((roundOut_cont hu).mono hs) ((roundOut_inj hu).mono hs)
  rw [← hZ] at hσ
  refine ⟨σ, hP, hs, hσ, hσ.simple.2 hP, fun t ht h x hx => ?_⟩
  have hx1 : x ∈ 𝕀 := ⟨hx.1, hx.2.trans ht.2⟩
  have h0 : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have h1 : σ t ∈ 𝕀 := ⟨hσ.zero ▸ hσ.mono.monotoneOn h0 ht ht.1, hσ.one ▸ hσ.mono.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have h2 : roundOut u (P.run x) ∈ (Z.part 0 (σ t)).trace := by
    rw [N15_1.trace_part _ le_rfl h1.1 h1.2, ← hσ.run x hx1]
    exact ⟨σ x, ⟨hσ.zero ▸ hσ.mono.monotoneOn h0 hx1 hx.1, hσ.mono.monotoneOn hx1 ht hx.2⟩, rfl⟩
  refine ⟨(h h2).2, fun e => ?_⟩
  have h3 := roundOut_half hu (hs ⟨x, hx1, rfl⟩) (h h2).1
  rw [e] at h3
  obtain ⟨y, -, h4⟩ := h3
  exact OnePoint.coe_ne_infty _ h4

theorem Shown.time {Z P : Curve} {A : Set Sph} {σ : ℝ → ℝ} (h : Shown Z P u A σ) {s : ℝ} (hs : s ∈ 𝕀) : ∃ t ∈ 𝕀, σ t = s := by
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one h.seen.cont.continuousOn (show s ∈ Icc (σ 0) (σ 1) by rwa [h.seen.zero, h.seen.one])
  exact ⟨t, ht, e⟩

/-- **Two candidates, one common piece.** -/
theorem contStep : ContStep := by
  intro D K w u p d d' hc hd hd'
  have hK : 4 < K := by linarith [hc.hK]
  have hk := dual_flowing hK
  obtain ⟨C, C₀, hC, hsub, hFl, G, Q, E, hLd⟩ := exists_samples hk
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  have hkeep : ∀ᵐ g ∂w.field K, ∀ i ∈ PV p D d u, Keeps (dual K) i.θ (w.outerSteps K) z (centeredOut (dual K) g) :=
    (ae_ball_iff (PV p D d u).finite_toSet.countable).2 fun i _ => ae_keeps hK hz i.θ
  have hbv := outerSteps_valid K w
  filter_upwards [ae_goodPath hC hz hc hd, ae_goodPath hC hz hc hd', hkeep, ae_fine hc hd, ae_fine hc hd', ae_prg hK hC hc.hw hd (PV_valid hc hd) (PV_angles hc),
    ae_prg hK hC hc.hw hd' (PV_valid hc hd') (PV_angles hc)] with g f1 f2 f3 f4 f5 f6 f7 ha ha' Z Z' s hs s' hs' q hq q' hq' hmiss h hne
  obtain ⟨N, hN, e1⟩ := disc_path hc hd (f4 ha) (f6 ha)
  obtain ⟨N', hN', e2⟩ := disc_path hc hd' (f5 ha') (f7 ha')
  have hs1 : s ∈ 𝕀 := ⟨hs.1.le, hs.2.le⟩
  have hs1' : s' ∈ 𝕀 := ⟨(hs.1.trans hs'.1).le, hs'.2.le⟩
  have hq1 : q ∈ 𝕀 := ⟨hq.1.le, hq.2.le⟩
  have hq1' : q' ∈ 𝕀 := ⟨(hq.1.trans hq'.1).le, hq'.2.le⟩
  -- both paths move
  have move : ∀ {d : Candidate} {N : ℕ} {Z : Curve} {s s' : ℝ},
      Prg (dual K) C (clean (w.outerSteps K)) (root d) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) (centeredOut (dual K) g) →
      Z = (hpth (dual K) (root d) (PV p D d u) (d.slit K w g) N).map (roundOut u) → s ∈ 𝕀 → s' ∈ 𝕀 → s ≤ s' → (Z.part s s').Nontrivial →
      (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).state.past.Nontrivial := by
    intro d N Z s s' hP hZ hs hs' hss hne
    have h1 : Z.trace.Nontrivial := by
      refine Set.Nontrivial.mono (show (Z.part s s').trace.Nontrivial from hne) ?_
      rw [N15_1.trace_part _ hs.1 hss hs'.2]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, ⟨hs.1.trans hx.1, hx.2.trans hs'.2⟩, rfl⟩
    rw [hZ, N19_2.trace_map_eq (hP.way_sub N) (roundOut_cont hc.hu), (hP.way_facts N).2.2] at h1
    exact Set.nontrivial_of_image _ _ (Set.nontrivial_of_image _ _ h1)
  have m1 := move (f6 ha) e1 hs1 hs1' hs'.1.le hne
  have m2 := move (f7 ha') e2 hq1 hq1' hq'.1.le (by rw [← h]; exact hne)
  have G₁ := f1 ha N hN m1
  have G₂ := f2 ha' N' hN' m2
  obtain ⟨σ, S₁⟩ := shown hc.hu (A := p.aim D 0) (G₁.prg.way_simple m1) (G₁.prg.way_sub N) e1
  obtain ⟨ρ, S₂⟩ := shown hc.hu (A := p.aim D 0) (G₂.prg.way_simple m2) (G₂.prg.way_sub N') e2
  obtain ⟨t, ht, rfl⟩ := S₁.time hs1
  obtain ⟨t', ht', rfl⟩ := S₁.time hs1'
  obtain ⟨v, hv, rfl⟩ := S₂.time hq1
  obtain ⟨v', hv', rfl⟩ := S₂.time hq1'
  have htt := (S₁.seen.mono.lt_iff_lt ht ht').1 hs'.1
  have hvv := (S₂.seen.mono.lt_iff_lt hv hv').1 hq'.1
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun e => by rw [← e, S₁.seen.zero] at hs; exact lt_irrefl _ hs.1
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun e => by rw [← e, S₂.seen.zero] at hq; exact lt_irrefl _ hq.1
  have h1 := (common_iff (roundOut_inj hc.hu) S₁.simple S₂.simple S₁.image S₂.image S₁.sub S₂.sub S₁.seen S₂.seen ht.1 htt ht'.2 hv.1 hvv hv'.2).1 h
  have hbj : ∀ y c, (∀ᶠ z in 𝓝[≠] y, (clean (w.outerSteps K)).value z = c) → y ∉ (clean (w.outerSteps K)).changes :=
    fun y c h5 h6 => clean_jump hbv h6 h5
  have hlen : ∀ d : Candidate, (PV p D d u).length = p.letters.length := fun d => planOf_length
  have hpos : 0 < (PV p D d u).length := List.length_pos_iff.2 (PV_valid hc hd).1
  have h2 := G₁.tail hLd hsub hFl (clean_valid hbv) hbj G₂ hpos ((hlen d').trans (hlen d).symm) (fun j i i' hi hi' => ?_) f3 ht0 htt ht'.2 hv0 hvv hv'.2
    (S₁.first t' ht' fun x hx => hmiss (Or.inl hx)) (S₂.first v' hv' fun x hx => hmiss (Or.inr hx)) h1
  · have h3 := (common_iff (roundOut_inj hc.hu) S₁.simple S₂.simple S₁.image S₂.image S₁.sub S₂.sub S₁.seen S₂.seen ht.1 (htt.trans_le ht'.2) le_rfl
      hv.1 (hvv.trans_le hv'.2) le_rfl).2 h2
    rw [S₁.seen.one, S₂.seen.one] at h3
    exact h3
  · have hj : j < p.letters.length := hlen d ▸ (List.getElem?_eq_some_iff.1 hi).1
    unfold PV at hi hi'
    rw [planOf_get hj] at hi hi'
    rw [← Option.some.inj hi, ← Option.some.inj hi']; rfl

end IGBlueprint.Lib.N47_3Fin
