import IGBlueprint.Lib.N40_2RepRead

/-!
# Node 40.3: the pair at the end of a run, as a measurable function of the field

`run_ends`: there are countably many measurable functions `X k` with values in the pairs of a state and a field, and
measurable events `E k`, such that almost surely an event `E k` occurs, and on `E k` the pair `X k` describes the run at its
end. Every `X k` avoids each null set of its stage almost surely.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N22_1Fin (rayDecode rayCode rayDecode_rayCode)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- The sum of the weights, each times its turn number. -/
def turnSum (S : List (ℝ × ℤ)) : ℝ := (S.map fun x : ℝ × ℤ => x.1 * (x.2 : ℝ)).sum

theorem turnSum_turn (S : List (ℝ × ℤ)) (δ : ℝ) : turnSum (turnS S δ) = turnSum S := by
  simp [turnSum, turnS]

/-- One possible end of a run: a stage, a pair and an event. -/
structure End (p : Seed) (Ω : Type) [MeasurableSpace Ω] where
  S : List (ℝ × ℤ)
  j : ℕ
  θ : ℝ
  X : Ω → St × DiskField
  E : Set Ω
  stage : N40_2Rep.Stage p S j θ
  sum : turnSum S = p.ρ
  mX : Measurable X
  mE : MeasurableSet E

/-- The time of the state is the time of a change, if there is a change. -/
def Lst (y : St) : Prop := y.2.2.2.1 ≠ [] → ∃ i ∈ y.2.2.2.1, i.2 = y.2.2.1

theorem exists_ends (hF : Choice p F) (hp : p.sector K) {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)}
    (hB : ∀ S j, badF F S j ∪ fillN p ⊆ B S j) (L : List Chg) :
    ∀ (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (X : Ω → St × DiskField), N40_2Rep.Stage p S j θ → turnSum S = p.ρ →
      Measurable X →
      ∃ (κ : Type) (_ : Countable κ) (W : κ → End p Ω),
        (∀ k N, Nul p (W k).S (W k).j N → ∃ N₀, Nul p S j N₀ ∧ ∀ ω, X ω ∉ N₀ → (W k).X ω ∉ N) ∧
        ∀ ω g c, Inv F p g S j θ c (X ω) → Lst (X ω).1 → c.done = false → Trk F p B L S j θ (X ω) →
          (∀ i ∈ L.head?, ∀ t, i.1.1 c.stages c.e = some t → (X ω).1.2.2.1 < t) →
          (∃ k, ω ∈ (W k).E) ∧ ∀ k, ω ∈ (W k).E →
            Inv F p g (W k).S (W k).j (W k).θ (runL F p g L c) ((W k).X ω) ∧ Lst ((W k).X ω).1 := by
  classical
  induction L with
  | nil =>
    intro S j θ X hs hq hX
    exact ⟨Unit, inferInstance, fun _ => ⟨S, j, θ, X, univ, hs, hq, hX, .univ⟩, fun _ N hN => ⟨N, hN, fun _ h => h⟩,
      fun ω g c h hl _ _ _ => ⟨⟨(), mem_univ _⟩, fun _ _ => ⟨h, hl⟩⟩⟩
  | cons i L ih =>
    intro S j θ X hs hq hX
    have hr := reads _ i.2.1
    set u : Ω → Instructions × Crd := fun ω => ((X ω).1.2.2.2.1, extP F j (X ω)) with hu
    have hum : Measurable u := hX.fst.snd.snd.snd.fst.prodMk ((measurable_extP hF).comp hX)
    have hT : Measurable fun ω => rdH i.1.1 i.2.1 (u ω) := hr.mh.comp hum
    set n : Ω → ℕ := fun ω => ⌈rdH i.1.1 i.2.1 (u ω) - (X ω).1.2.2.1⌉₊
    have hn : Measurable n := Nat.measurable_ceil.comp (hT.sub hX.fst.snd.snd.fst)
    let X' : Ω → St × DiskField := fun ω => nxP F p S j θ i (n ω) (X ω)
    have hX' : Measurable X' := meas_index
      (y := fun k ω => nxP F p S j θ i k (X ω)) hn fun k => (measurable_nxP hF i k).comp hX
    have hD : MeasurableSet (u ⁻¹' rdE i.1.1 i.2.1) := hum hr.mE
    obtain ⟨κ, hκ, W, hW, h0⟩ := ih _ _ _ X' (hs.next i.2.2) ((turnSum_turn _ _).trans hq) hX'
    refine ⟨Option κ, inferInstance, fun o => o.elim ⟨S, j, θ, X, (u ⁻¹' rdE i.1.1 i.2.1)ᶜ, hs, hq, hX, hD.compl⟩
      fun k => ⟨(W k).S, (W k).j, (W k).θ, (W k).X, u ⁻¹' rdE i.1.1 i.2.1 ∩ (W k).E, (W k).stage, (W k).sum, (W k).mX,
        hD.inter (W k).mE⟩, ?_, ?_⟩
    · rintro (_ | k) N hN
      · exact ⟨N, hN, fun _ h => h⟩
      · obtain ⟨N₁, h1, h2⟩ := hW k N hN
        refine ⟨⋃ m : ℕ, nxP F p S j θ i m ⁻¹' N₁, Nul.iUnion fun m => step_null i.2.1 hr hF hp hs i.1.2 m h1,
          fun ω hω => h2 ω fun hn' => hω (mem_iUnion.2 ⟨n ω, hn'⟩)⟩
    · intro ω g c h hl hd ht hlt
      have hc : ((c.stages, crd c.e) : Instructions × Crd) = u ω := Prod.ext h.stages h.crd_eq
      rw [runL_cons]
      by_cases hω : ω ∈ u ⁻¹' rdE i.1.1 i.2.1
      · set t := rdH i.1.1 i.2.1 (u ω) with htd
        have e : i.1.1 c.stages c.e = some t := (hr.read _ _ (h.good hs) _).2 ⟨by rw [hc]; exact hω, by rw [hc]⟩
        rw [step_some i hd e]
        have h1 := hlt i rfl t e
        have hn' : t ≤ (X ω).1.2.2.1 + n ω := by
          have : t - (X ω).1.2.2.1 ≤ n ω := Nat.le_ceil _
          linarith
        obtain ⟨v, hv, e1, -, h2⟩ := h.change hs i e h1 hn' hB (ht.2 (n ω)).here
        have hsv : (X' ω).1.2.2.1 = t := by
          show (nxP F p S j θ i (n ω) (X ω)).1.2.2.1 = t
          rw [e1]; exact hv
        obtain ⟨⟨k, hk⟩, h3⟩ := h0 ω g _ h2 (fun _ => ⟨(θ, (X' ω).1.2.2.1), by
          rw [hsv, e1, ← hv]; exact List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩) rfl (ht.2 (n ω)) fun k _ s hks => by
          refine k.2.1.2.1 _ _ _ hks (θ, (X' ω).1.2.2.1) ?_
          rw [h2.stages, hsv, e1, ← hv]
          exact List.mem_append_right _ (List.mem_singleton.2 rfl)
        refine ⟨⟨some k, hω, hk⟩, ?_⟩
        rintro (_ | k) hk
        · exact absurd hω hk
        · exact h3 k hk.2
      · have e : i.1.1 c.stages c.e = none := by
          refine Option.eq_none_iff_forall_ne_some.2 fun s hs' => hω ?_
          have := ((hr.read _ _ (h.good hs) _).1 hs').1
          rwa [hc] at this
        rw [step_none i hd e, runL_done L rfl]
        refine ⟨⟨none, hω⟩, ?_⟩
        rintro (_ | k) hk
        · exact ⟨h.done, hl⟩
        · exact absurd hk.1 hω

/-- **The end of a run is a measurable function of the field**, with countably many forms. -/
theorem run_ends (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∃ (κ : Type) (_ : Countable κ) (W : κ → End p (WPField p.r)),
      (∀ k N, Nul p (W k).S (W k).j N → ∀ᵐ x ∂wpField p.r, (W k).X x ∉ N) ∧
      ∀ᵐ x ∂wpField p.r, (∃ k, x ∈ (W k).E) ∧
        ∀ k, x ∈ (W k).E → Inv F p x.rep (W k).S (W k).j (W k).θ (runF F u p x.rep) ((W k).X x) ∧ Lst ((W k).X x).1 := by
  obtain ⟨L, hL⟩ := exists_changes hu
  have hX (n : ℕ) : AEMeasurable (startP p u.first n) (wpField p.r) :=
    (startMeasPart K p u.first n hp hu.1).1.prodMk (startMeasPart K p u.first n hp hu.1).2
  have ho := originPart K p u.first hp hu.1
  set e₀ : WPField p.r → PlaneRay := ho.1.mk _ with he₀
  have hm₀ : Measurable e₀ := ho.1.measurable_mk
  obtain ⟨N, hN, hNe⟩ : ∃ N : WPField p.r → ℕ, Measurable N ∧ ∀ x, e₀ x ∈ N22_1Fin.Good → ∀ i ∈ L.head?, ∀ t,
      i.1.1 [] (e₀ x) = some t → -(N x : ℝ) < t := by
    rcases L with _ | ⟨i, L⟩
    · exact ⟨fun _ => 0, measurable_const, fun x _ i hi => by simp at hi⟩
    · have hr := reads _ i.2.1
      have h1 : Measurable fun x => rdH i.1.1 i.2.1 (([] : Instructions), crd (e₀ x)) :=
        hr.mh.comp (measurable_const.prodMk (measurable_crd.comp hm₀))
      refine ⟨fun x => ⌈-rdH i.1.1 i.2.1 (([] : Instructions), crd (e₀ x))⌉₊ + 1,
        (Nat.measurable_ceil.comp h1.neg).add_const 1, fun x hx k hk t ht => ?_⟩
      obtain rfl : i = k := by simpa using hk
      have h2 := ((hr.read _ _ hx t).1 ht).2
      have h3 := Nat.le_ceil (-rdH i.1.1 i.2.1 (([] : Instructions), crd (e₀ x)))
      show -((⌈-rdH i.1.1 i.2.1 (([] : Instructions), crd (e₀ x))⌉₊ + 1 : ℕ) : ℝ) < t
      rw [h2] at h3 ⊢
      push_cast; linarith
  have hst := stage_one (p := p) hu.1
  choose κ hκ W hW h0 using fun n => exists_ends hF hp (B := fun S j => badF F S j ∪ fillN p) (fun _ _ => subset_rfl) L
    _ _ _ ((hX n).mk _) hst (by simp [turnSum]) (hX n).measurable_mk
  refine ⟨Σ n, κ n, inferInstance, fun k => ⟨(W k.1 k.2).S, (W k.1 k.2).j, (W k.1 k.2).θ, (W k.1 k.2).X,
    N ⁻¹' {k.1} ∩ (W k.1 k.2).E, (W k.1 k.2).stage, (W k.1 k.2).sum, (W k.1 k.2).mX,
    (hN (measurableSet_singleton _)).inter (W k.1 k.2).mE⟩, ?_, ?_⟩
  · rintro ⟨n, k⟩ M hM
    obtain ⟨N₀, h1, h2⟩ := hW n k M hM
    filter_upwards [(startPart K p u.first F n hp hu.1 hF).1 N₀ h1, (hX n).ae_eq_mk] with x h3 h4
    exact h2 x (by rw [← h4]; exact h3)
  filter_upwards [start_inv hp hu.1 hF, start_trk hp hu.1 hF (nul_ok hp hF) L, ho.1.ae_eq_mk,
    ae_all_iff.2 fun n => (hX n).ae_eq_mk] with x h1 h2 h3 h4
  have e2 : e₀ x = originRay p u.first x.rep := h3.symm
  have hg : e₀ x ∈ N22_1Fin.Good := by rw [e2]; exact (h1 0).good hst
  rw [runF_eq hL]
  obtain ⟨⟨k, hk⟩, h5⟩ := h0 (N x) x x.rep _ (h4 (N x) ▸ h1 (N x)) (fun hne => by
    rw [← h4 (N x)] at hne; exact absurd rfl hne) rfl (h4 (N x) ▸ h2 (N x)) fun i hi t ht => by
    rw [← h4]
    refine hNe x hg i hi t ?_
    rw [e2]; exact ht
  refine ⟨⟨⟨N x, k⟩, rfl, hk⟩, ?_⟩
  rintro ⟨n, k'⟩ ⟨hn, hk'⟩
  obtain rfl : N x = n := hn
  exact h5 k' hk'

end IGBlueprint.Lib.N40_3Fin
