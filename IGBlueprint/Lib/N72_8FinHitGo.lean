import IGBlueprint.Lib.N72_8FinHitArr

/-!
# Node 72.8, `HitStep`: how the walk goes on at a real point

`hit_flow`: inside a flow stage. `hit_start`: at the start of a flow stage; if the walk was stopped there by a test at a limit of landings, `N59_1Fin.FlowStep` compares it with the walk
without the stop. `arr_all`, `hit_all`: at all real points after the first turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_6Fin (stg)
open QuantumZipper (Hbar)

variable {k θ : ℝ} {C C₀ : Set Sample} {b : Steps} {u : BoundaryPlan} {ω g : HField} {A B B' : Curve} {i : BoundaryTurn} {n : ℕ} {T T' o e o₂ e₂ y c : ℝ} {σ : Side}

theorem Tc.trans {x y z : ℝ} (h : Tc A B x y) (h' : Tc B B' y z) : Tc A B' x z := ⟨h.hu, h'.he, h.eq.trans h'.eq⟩

/-- **A real point inside a flow stage.** -/
theorem hit_flow (hA : A.Simple) {t₀ t₁ : ℝ} {F : SphereMap} {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {ϑ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0}
    (hF : Flow k C b i 0 g stem0 B t₀ t₁ F q w l f ϑ X κ) (hbv : b.valid) (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes)
    (he : e ∈ Ioo t₀ t₁) (h : Tc A B o e) (h' : Tc A B o₂ e₂) (hlt : e < e₂) (hy : A.run o = realPt y) (hσ : 0 < σ.sign * y) : Hit C k i.θ b g A σ o y := by
  have hB := hF.simple
  have hyB : B.run e = realPt y := h.run ▸ hy
  have hσ' : 0 < σ.sign * (y - 0) := by rwa [sub_zero]
  have he0 : 0 < e := hF.clk.zero_le.trans_lt he.1
  have ho0 : 0 < o := h.zero.lt hB h he0
  refine ⟨?_, Or.inr ?_⟩
  · rcases hF.arr ⟨he.1, he.2.le⟩ (he.2.trans_le hF.clk.le_one) with h1 | h1
    exacts [Or.inl (h.lands hA hB h1), Or.inr (Or.inr (h.accAt hA hB he0 h1))]
  obtain ⟨hnear, q, hq, h1, h2⟩ := hF.go hb hbv he hyB hσ'
  obtain ⟨d', hd', hd⟩ := h'.down hA hB (c := min q e₂) ⟨he0.le.trans (le_min hq.1.le hlt.le), min_le_right _ _⟩
  have hed : e < min q e₂ := lt_min hq.1 hlt
  refine ⟨hnear, d', ⟨h.lt hB hd hed, hd.hu.2⟩, fun hl => ?_, fun hl => ?_⟩
  · exact rst_of hA hB h hd hed (min_le_left _ _) hq.2 (h1 (hl.imp (h.symm.lands hB hA) (h.symm.lineAt hB hA)))
  · obtain ⟨h3, a, ha, h4⟩ := h2 (h.symm.accAt hB hA ho0 hl)
    obtain ⟨a', ha', h5⟩ := h.down hA hB (c := max a 0) ⟨le_max_right _ _, (max_lt ha he0).le⟩
    refine ⟨h3, a', h5.lt hB h (max_lt ha he0), fun z hz hl' x hx => ?_⟩
    obtain ⟨z', hz', h6⟩ := h.symm.down hB hA (c := z) ⟨ha'.1.trans hz.1.le, hz.2.le⟩
    have h7 : z' < e := h6.lt hA h.symm hz.2
    exact rst_of hA hB h6.symm hd (h7.trans hed) (min_le_left _ _) hq.2
      (h4 z' ⟨(le_max_left _ _).trans_lt (h5.symm.lt hA h6 hz.1), h7⟩ (h6.lands hB hA hl') x (h6.run.trans hx))

/-- The statement of `FlowStep` for one carrier. -/
def FlowFor (k : ℝ) (C : Set Sample) : Prop := ∀ (b : Steps) (g : HField) (r r' : ℝ) (S S' A B : Curve), A.Simple → B.Simple →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, A.run t ∉ S.trace → B.run v ∉ S'.trace → Meet A B t v → ∀ y : ℝ,
      A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → 0 < σ.sign * (y - r') → ∀ q ∈ Ioc t 1, ∀ p ∈ Ioc v 1,
        (∀ a < t, ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = B.part e v ∧ (u = t ∧ e = v ∨ y ∉ b.changes) ∧
          Restart C k b g r S A σ u x q ∧ Restart C k b g r' S' B σ e x p) → Ahead A B t v

theorem off_stem0 (hσ : 0 < σ.sign * y) : realPt y ∉ stem0.trace := fun h => by
  rw [DefectA06.trace_const, mem_singleton_iff] at h
  have h1 : y = 0 := N7_3Fin.realPt_inj h
  rw [h1, mul_zero] at hσ; exact lt_irrefl _ hσ

namespace Wk

variable (W : Wk k C b u ω A)
include W

/-- **A real point at the start of a flow stage.** -/
theorem hit_start (hS : FlowFor k C₀) (hC : C ⊆ C₀) (_ : u[(stg k b u ω n).index]? = some i) (hr : (stg k b u ω n).state.runs k i.θ)
    {t₀ t₁ v : ℝ} {f : ℂ → ℂ} {ϑ : ℂ → ℝ} {κ : ℝ → ℝ≥0} (H : FlowIn k C b (shift ω (i.θ * chi k)) ω A (stg k b u ω n) i T T' B t₀ t₁ v f ϑ κ)
    (hT0 : 0 < T) (hTT : T < T') (hy : A.run T = realPt y) (hσ : 0 < σ.sign * y)
    (h : Arr k i.θ C b (shift ω (i.θ * chi k)) A (stg k b u ω n) σ T y) : Hit C k i.θ b (shift ω (i.θ * chi k)) A σ T y := by
  have hA := W.simple
  have hF := H.flow
  have hB := hF.simple
  have hσ' : 0 < σ.sign * (y - 0) := by rwa [sub_zero]
  have hyB : B.run t₀ = realPt y := H.tc.run ▸ hy
  have hT := hF.pos.tip hyB hσ' h.free
  have e1 : translate ((0 : ℝ) : ℂ) ∘ (stg k b u ω n).state.chart = (stg k b u ω n).state.chart := by rw [N42_1Fin.translate_zero]; rfl
  have hR := restart_self hF.pos hF.test (inj_path W.hk hF.pos hF.ok) (by rw [e1]; exact H.map) hT
  have hv0 : t₀ < v := H.tc.symm.lt hA H.tc'.symm hTT
  have ht0 : 0 < t₀ := H.tc.zero.symm.lt hA H.tc.symm hT0
  have ht1 : t₀ < t₁ := hv0.trans_le H.mem.2
  have hnear := hF.pos.near W.hk.1 hT (P := fun v => -2 < v) ((ready_iff.1 hr.2).2 σ)
  refine ⟨h.arr, Or.inr ⟨hnear, ?_⟩⟩
  by_cases hacc : AccAt A T
  swap
  · exact ⟨T', ⟨hTT, H.tc'.hu.2⟩, fun _ => rst_of hA hB H.tc H.tc' hv0 H.mem.2 hF.clk.le_one hR, fun h => absurd h hacc⟩
  rcases h.how with h1 | h1 | ⟨j, B₁, s₀, s₁, v₁, F₁, q₁, w₁, l₁, f₁, ϑ₁, X₁, κ₁, hF₁, hj, hv₁, htc, hR₁⟩
  · exact absurd hacc (line_not_acc hA H.tc.hu.2 h1)
  · exact absurd hr.2 h1
  -- the walk without the stop goes on together with the next stage
  have hB₁ := hF₁.simple
  have hT1 : T < 1 := hTT.trans_le H.tc'.hu.2
  have hv10 : 0 < v₁ := hF₁.clk.zero_le.trans_lt hv₁.1
  have hv11 : v₁ < 1 := hv₁.2.trans_le hF₁.clk.le_one
  have hTB : Tc B₁ B v₁ t₀ := htc.symm.trans H.tc
  have hy₁ : B₁.run v₁ = realPt y := htc.run ▸ hy
  obtain ⟨p, hp, q, hq, h2⟩ := hS b _ 0 0 stem0 stem0 B₁ B hB₁ hB v₁ ⟨hv10, hv11⟩ t₀ ⟨ht0, ht1.trans_le hF.clk.le_one⟩ (by rw [hy₁]; exact off_stem0 hσ)
    (by rw [hyB]; exact off_stem0 hσ) ⟨0, ⟨le_rfl, hv10⟩, 0, ⟨le_rfl, ht0⟩, hTB.eq⟩ y hy₁ σ hσ' hσ' s₁ ⟨hv₁.2, hF₁.clk.le_one⟩ t₁ ⟨ht1, hF.clk.le_one⟩
    fun a ha => ⟨v₁, ⟨ha, le_rfl⟩, t₀, ⟨ht0, le_rfl⟩, y, arc_point hTB.run, Or.inl ⟨rfl, rfl⟩, restart_mono hC hR₁, restart_mono hC hR⟩
  have hpq : Tc B₁ B p q := hTB.up hB₁ hB hp.1 hp.2 hq.1 hq.2 h2
  have hd1 : v₁ < min p s₁ := lt_min hp.1 hv₁.2
  obtain ⟨d₂, hd₂, h3⟩ := hpq.symm.down hB hB₁ (c := min p s₁) ⟨hv10.le.trans hd1.le, min_le_left _ _⟩
  have hd2 : t₀ < d₂ := hTB.symm.lt hB₁ h3 hd1
  have hd : t₀ < min d₂ v := lt_min hd2 hv0
  obtain ⟨d', hd', h4⟩ := H.tc'.down hA hB (c := min d₂ v) ⟨ht0.le.trans hd.le, min_le_right _ _⟩
  obtain ⟨d₁, hd₁, h5⟩ := h3.symm.down hB₁ hB (c := min d₂ v) ⟨ht0.le.trans hd.le, min_le_left _ _⟩
  have h6 : Tc A B₁ d' d₁ := h4.trans h5.symm
  have hd₁s : d₁ ≤ s₁ := hd₁.2.trans (min_le_right _ _)
  refine ⟨d', ⟨H.tc.lt hB h4 hd, h4.hu.2⟩, fun _ => rst_of hA hB H.tc h4 hd ((min_le_right _ _).trans H.mem.2) hF.clk.le_one hR, fun _ => ⟨?_, ?_⟩⟩
  · exact hF₁.no_change W.jump ⟨hv₁.1, hv₁.2.le⟩ hv11 hy₁ hσ'
  have hside : ∀ᶠ z in 𝓝 T, 0 < σ.sign * ((value (A.run z)).re - 0) :=
    (re_cont A hy).eventually ((isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))).mem_nhds hσ')
  obtain ⟨a, ha, h7⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds (s := Iio T) hside)
  obtain ⟨a', ha', h8⟩ := htc.down hA hB₁ (c := s₀) ⟨hF₁.clk.zero_le, hv₁.1.le⟩
  refine ⟨max a a', max_lt ha (h8.lt hB₁ htc hv₁.1), fun z hz hl x hx => ?_⟩
  obtain ⟨z', hz', h9⟩ := htc.symm.down hB₁ hA (c := z) ⟨ha'.1.trans ((le_max_right _ _).trans hz.1.le), hz.2.le⟩
  have h10 : z' < v₁ := h9.lt hA htc.symm hz.2
  have h11 : v₁ < d₁ := hTB.lt hB h5 hd
  have h12 := h7 ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩
  simp only [mem_ofPred_eq] at h12
  rw [hx] at h12
  exact rst_of hA hB₁ h9.symm h6 (h10.trans h11) hd₁s hF₁.clk.le_one
    (hF₁.restart ⟨h8.symm.lt hA h9 ((le_max_right _ _).trans_lt hz.1), h10.trans hv₁.2⟩ (h9.lands hB₁ hA hl) (h9.run.trans hx) h12).1

variable {n₀ : ℕ} (h0 : At k b u ω A n₀ c)
  (hθ : ∀ m i, n₀ ≤ m → ¬ (stg k b u ω m).ended u → u[(stg k b u ω m).index]? = some i → i.θ = θ)
include h0 hθ

omit W h0 hθ in
theorem next_ended (hd : (stg k b u ω n).ended u) : stg k b u ω (n + 1) = stg k b u ω n := by
  rw [show stg k b u ω (n + 1) = (stg k b u ω n).step k u from atStage_succ n, step_ended hd]

/-- **The arrival at the ends of all stages** after the first turns. -/
theorem arr_all (m : ℕ) (hm : n₀ ≤ m) : ∀ T, At k b u ω A m T → c < T → T < 1 → ∀ (σ : Side) (y : ℝ), A.run T = realPt y → 0 < σ.sign * y →
    Arr k θ C b (shift ω (θ * chi k)) A (stg k b u ω m) σ T y := by
  induction m, hm using Nat.le_induction with
  | base => exact fun T hT hc => absurd (W.at_unique h0 hT) hc.ne
  | succ m hm ih =>
    intro T' hT' hc h1 σ y hy hσ
    by_cases hd : (stg k b u ω m).ended u
    · have e := next_ended hd
      rw [e]
      exact ih T' ⟨hT'.mem, by rw [← e]; exact hT'.eq⟩ hc h1 σ y hy hσ
    obtain ⟨hdone, i, -, hi⟩ := exists_turn hd
    obtain rfl := hθ m i hm hd hi
    by_cases hr : (stg k b u ω m).state.runs k i.θ
    · obtain ⟨T, hT, hAt, B, t₀, t₁, v, f, ϑ, κ, H⟩ := W.flow_step hd hi hr hT'
      rcases hT.2.lt_or_eq with e | e
      · exact W.arr_flow hd hi hr H e h1 hy hσ
      · subst e
        refine W.arr_flow0 hd hi hr ?_ hAt hT' (ih T hAt hc h1 σ y hy hσ)
        by_contra h2
        have h3 := H.pos (pos_iff_ne_zero.2 h2)
        exact lt_irrefl _ (H.tc.lt H.flow.simple H.tc' h3)
    · rcases W.line_step hd hi hr hT' with ⟨h2, hAt⟩ | ⟨T, hT, hAt, f, ϑ, ξ, hL⟩
      · exact W.arr_line0 hd hi hr h2 hAt hT' (ih T' hAt hc h1 σ y hy hσ)
      · exact W.arr_line hd hi hr hL hT.2 h1 hT' hy hσ

/-- **All real points** after the first turns. -/
theorem hit_all (hS : FlowFor k C₀) (hC : C ⊆ C₀) (m : ℕ) (hm : n₀ ≤ m) : ∀ T, At k b u ω A m T → ∀ o ∈ Ioo c T, ∀ (σ : Side) (y : ℝ), A.run o = realPt y →
    0 < σ.sign * y → Hit C k θ b (shift ω (θ * chi k)) A σ o y := by
  induction m, hm using Nat.le_induction with
  | base => exact fun T hT o ho => absurd (W.at_unique h0 hT) (ho.1.trans ho.2).ne
  | succ m hm ih =>
    intro T' hT' o ho σ y hy hσ
    by_cases hd : (stg k b u ω m).ended u
    · have e := next_ended hd
      exact ih T' ⟨hT'.mem, by rw [← e]; exact hT'.eq⟩ o ho σ y hy hσ
    have ho1 : o < 1 := ho.2.trans_le hT'.mem.2
    have ho0 : 0 < o := h0.mem.1.trans_lt ho.1
    have hσ' : 0 < σ.sign * (y - 0) := by rwa [sub_zero]
    obtain ⟨hdone, i, -, hi⟩ := exists_turn hd
    have hi' := hθ m i hm hd hi
    by_cases hr : (stg k b u ω m).state.runs k i.θ
    · obtain ⟨T, hT, hAt, B, t₀, t₁, v, f, ϑ, κ, H⟩ := W.flow_step hd hi hr hT'
      rcases lt_trichotomy o T with e | rfl | e
      · exact ih T hAt o ⟨ho.1, e⟩ σ y hy hσ
      · have h1 := W.arr_all h0 hθ m hm o hAt ho.1 ho1 σ y hy hσ
        subst hi'
        exact W.hit_start hS hC hi hr H ho0 ho.2 hy hσ h1
      · subst hi'
        obtain ⟨e', he', h1⟩ := H.tc'.symm.down H.flow.simple W.simple (c := o) ⟨ho0.le, ho.2.le⟩
        have h2 : e' < v := h1.lt W.simple H.tc'.symm ho.2
        exact hit_flow W.simple H.flow W.valid W.jump ⟨H.tc.symm.lt W.simple h1 e, h2.trans_le H.mem.2⟩ h1.symm H.tc' h2 hy hσ
    · rcases W.line_step hd hi hr hT' with ⟨-, hAt⟩ | ⟨T, hT, hAt, f, ϑ, ξ, hL⟩
      · exact ih T' hAt o ho σ y hy hσ
      rcases lt_trichotomy o T with e | rfl | e
      · exact ih T hAt o ⟨ho.1, e⟩ σ y hy hσ
      · have h1 := W.arr_all h0 hθ m hm o hAt ho.1 ho1 σ y hy hσ
        subst hi'
        exact ⟨h1.arr, Or.inl (hL.go ⟨le_rfl, ho.2⟩ hy hσ')⟩
      · subst hi'
        exact ⟨Or.inr (Or.inl (hL.lineAt ⟨e, ho.2.le⟩ ho1 hy)), Or.inl (hL.go ⟨e.le, ho.2⟩ hy hσ')⟩

end Wk

end IGBlueprint.Lib.N72_8Fin
