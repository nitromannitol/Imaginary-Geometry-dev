import IGBlueprint.Lib.N28_2FinPerSeen
import IGBlueprint.Lib.N28_2P6
import IGBlueprint.Lib.N28_2P7Side
import IGBlueprint.Lib.N27_3K12
import IGBlueprint.Lib.N27_5FinGateB
import IGBlueprint.Lib.N29_2ChartInverse

/-!
# Node 28.2, piece P11: almost surely every frame of two ordinary rays is seen

`measurable_pre`, `measurable_back`: the domains and the base points seen through a measurable family of charts.
`ae_nice`: the facts of the reference gate hold almost surely for such a family, for the product with the law of the
parameter. `ae_seen`: every frame of two ordinary rays is seen in the reference gate from both sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)

namespace IGBlueprint.Lib.N28_2P11

open IGBlueprint.Lib.N27_3K1 (Dom)
open IGBlueprint.Lib.N27_5Fin (Lead regions_open regions_compl countable_regions ae_gateFacts)
open IGBlueprint.Lib.N28_2Fin (Fine ratC)

/-! ### Measurability -/

section Family

variable {Y : Type} [MeasurableSpace Y] {Φ : Y → ℂ → ℂ}

/-- The domains seen in a measurable family of charts. -/
theorem measurable_pre (hm : ∀ u, Measurable fun y => Φ y u) (hc : ∀ y, ContinuousOn (Φ y) H) {D : Set ℂ}
    (hD : IsOpen D) : MeasurableSet {q : Y × ℂ | q.2 ∈ pre (Φ q.1) D} := by
  have h1 : Measurable (Function.uncurry fun (w : H) (y : Y) => Φ y w) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun y => continuousOn_iff_continuous_domRestrict.1 (hc y)) fun w => hm w
  have h2 : MeasurableEmbedding (Prod.map id ((↑) : H → ℂ) : Y × H → Y × ℂ) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe N28_2FinPer.isOpen_H.measurableSet)
  have h3 := h2.measurableSet_image' ((h1.comp measurable_swap) hD.measurableSet)
  convert h3 using 1
  ext ⟨y, w⟩
  constructor
  · rintro ⟨h4, h5⟩
    exact ⟨(y, ⟨w, h4⟩), h5, rfl⟩
  · rintro ⟨⟨y', w'⟩, h4, h5⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
    exact ⟨w'.2, h4⟩

/-- The base points seen in a measurable family of charts. -/
theorem measurable_back (hm : ∀ u, Measurable fun y => Φ y u) (hc : ∀ y, ContinuousOn (Φ y) H)
    (hi : ∀ y, InjOn (Φ y) H) (p : ℂ) : Measurable fun y => back (Φ y) p :=
  N29_2.measurable_invFunOn_chart (V := hWin) hc hi (fun u _ => hm u) p

/-- An almost sure fact on the second factor of a product. -/
theorem ae_snd {Z : Type} [MeasurableSpace Z] (ν : Measure Y) {μ : Measure Z} [SFinite μ] {p : Z → Prop}
    (h : ∀ᵐ z ∂μ, p z) : ∀ᵐ q ∂ν.prod μ, p q.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

/-- **The facts of the reference gate for a measurable family of charts.** -/
theorem ae_nice {k : ℝ} (hk : flowing k) (hL : GateLand k) (hF : N28_2P7.GateFirst k) (hA : GateAhead k)
    {𝒩 : Set Nest} (h𝒩 : 𝒩.Countable) (hv𝒩 : ∀ N ∈ 𝒩, N.valid) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hm : ∀ u, Measurable fun y => Φ y u) (hd : ∀ y, DifferentiableOn ℂ (Φ y) H) (hi : ∀ y, InjOn (Φ y) H)
    (α β : ℝ) (e : Side) :
    ∀ᵐ w ∂ν.prod (gateOf k 0 e.sign α β).steps.law,
      GateNice 𝒩 k α β e (pre (Φ w.1)) (fun i => back (Φ w.1) (ratC i)) w.2 := by
  have hs : (0 : ℝ) ≠ e.sign := by cases e <;> norm_num [Side.sign]
  have hg : (gateOf k 0 e.sign α β).valid k := gateOf_valid hs
  obtain ⟨hv, -, hfa, -⟩ := id hg
  have hP := N27_4Fin.prob_steps hk hv
  have hc := fun y => (hd y).continuousOn
  obtain ⟨Γ, ζ, hΓ⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := (gateOf k 0 e.sign α β).x)
    (θ := (gateOf k 0 e.sign α β).α) (N27_4Fin.gff_law hv)
  have hpath := N28_2P7.ae_path hk hv (N27_4Fin.ready_of_free hk.1 hv hfa) hΓ
  have hland : ∀ᵐ w ∂ν.prod (gateOf k 0 e.sign α β).steps.law, (gateOf k 0 e.sign α β).ordered k e →
      ∀ D ∈ regions, ∀ N ∈ 𝒩, ∀ i : ℚ × ℚ,
        let a := (gateOf k 0 e.sign α β).first k w.2; let b := (gateOf k 0 e.sign α β).second k w.2
        ∀ τ ∈ Ioo (0 : ℝ) 1, b.pos τ ∈ a.earlier 1 → (∃ r ∈ Ioo 0 τ, ∀ v ∈ Ioo r τ, b.pos v ∉ a.earlier 1) →
          ∀ (χ : ℂ → ℂ) (ω : ℂ → ℝ), Lands (pre (Φ w.1) D) (a.earlier 1 ∪ b.earlier τ) (back (Φ w.1) (ratC i)) N
            e.opp b.pos τ χ → Lift H χ ω → ∃ τ' ∈ Ioo (0 : ℝ) 1, LandRead k N e.opp χ ω w.2 b.pos τ τ' := by
    by_cases ho : (gateOf k 0 e.sign α β).ordered k e
    · have h1 := (ae_ball_iff countable_regions).2 fun D hD => (ae_ball_iff h𝒩).2 fun N hN =>
        ae_all_iff.2 fun i : ℚ × ℚ => hL ho ν (D := fun y => pre (Φ y) D)
          (fun y => ⟨isOpen_pre (hd y) (regions_open hD), fun w hw => hw.1⟩) (measurable_pre hm hc (regions_open hD))
          (u := fun y => back (Φ y) (ratC i)) (measurable_back hm hc hi _) (hv𝒩 N hN)
      exact h1.mono fun w hw _ => hw
    · exact ae_of_all _ fun w h => absurd h ho
  have hahead := (ae_ball_iff countable_regions).2 fun D hD => (ae_ball_iff h𝒩).2 fun N hN =>
    ae_all_iff.2 fun i : ℚ × ℚ => hA α β e ν (D := fun y => pre (Φ y) D)
      (fun y => ⟨isOpen_pre (hd y) (regions_open hD), fun w hw => hw.1⟩) (measurable_pre hm hc (regions_open hD))
      (u := fun y => back (Φ y) (ratC i)) (measurable_back hm hc hi _) (hv𝒩 N hN)
  have hside : ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law, (gateOf k 0 e.sign α β).ordered k e →
      let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
      ∀ τ ∈ Ioo (0 : ℝ) 1, b.pos τ ∈ a.earlier 1 → (∃ r ∈ Ioo 0 τ, ∀ v ∈ Ioo r τ, b.pos v ∉ a.earlier 1) →
        ∀ (D : Set ℂ) (w : ℂ) (N : Nest) (E' : Side) (χ : ℂ → ℂ), IsOpen D → D ⊆ H → N.valid →
          Lands D (a.earlier 1 ∪ b.earlier τ) w N E' b.pos τ χ → E' = e.opp := by
    by_cases ho : (gateOf k 0 e.sign α β).ordered k e
    · exact (N28_2P7.gate_side hk α β e ho).mono fun h hh _ => hh
    · exact ae_of_all _ fun h h' => absurd h' ho
  filter_upwards [ae_snd ν (ae_gateFacts hk hg), ae_snd ν hpath, ae_snd ν (hF α β e), ae_snd ν hside, hland, hahead]
    with w h1 h2 h3 h4 h5 h6
  obtain ⟨ρ, hρ⟩ := h2
  exact ⟨h1, fun s hs hH S hS => hρ.near hs hH hS 1, h3, h4, h5, h6⟩

end Family

/-! ### Every frame is seen -/

/-- The conclusion of `N28_2P6.chart_cut_rec` in one sample, for the region `D`, the side `e`, the cut times `S₀`, the
stage `n` and the point `q`, with the facts of the gate seen through the chart. -/
def CutSeen (𝒩 : Set Nest) (k : ℝ) {U : Window} (h : Fld U) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (γ : Fin 2 → Ray)
    (D : Set ℂ) (e : Side) (S₀ : Fin 2 → ℝ) (n : ℕ) (q : ℂ) : Prop :=
  ∃ (Φ : ℂ → ℂ) (t : ℂ → ℂ → ℝ) (a : ℂ → ℝ), DifferentiableOn ℂ Φ H ∧ InjOn Φ H ∧
    ∀ S₁ : Fin 2 → ℝ, (∀ i, S₀ i < S₁ i) → (∀ i, S₁ i ≤ Ray.endTime (around U (z i)) (γ i) n) →
      (∀ i, ∀ w ∈ closure D, w - z i ∈ points (exhauster (around U (z i)) n)) →
      (∀ i, InjOn (γ i n).η (Icc (S₀ i) (S₁ i))) → Ported D z (fun i => (S₀ i, (γ i n).absolute (S₀ i))) q →
      (∀ i, ∀ u ∈ Ioc (S₀ i) (S₁ i),
        (γ i n).η u + z i ∈ chamber D z (fun i => (S₀ i, (γ i n).absolute (S₀ i))) q) →
      BijOn Φ H (chamber D z (fun i => (S₀ i, (γ i n).absolute (S₀ i))) q) ∧
      ∀ L ⊆ H, IsCompact L → ∃ (c : Fin 2 → ℤ) (Ob : Window) (h₀ : HField),
        GateNice 𝒩 k (ang θ c 0) (ang θ c 1) e (pre Φ) (fun i => back Φ (ratC i)) h₀ ∧
        L ⊆ points Ob ∧ points Ob ⊆ H ∧ IsConnected (points Ob) ∧ Lift H Φ a ∧ PairLift H Φ t ∧
        (∀ u ∈ H, Tendsto (t u) (𝓝[≠] u) (𝓝 (a u))) ∧
        coordField Ob Φ a (chi k) h = restrictField Ob h₀ ∧
        ∀ i, ∃ τ, Lead k ⟨Ob, Φ, t, a⟩ (Passage.ray U (z i) (γ i) k (θ i))
          (boundaryPassage k (ang θ c i) ((gte k e.sign θ c).steps.line k (rts e.sign i) (ang θ c i) h₀)) τ
          (S₀ i) (S₁ i) (c i)

section Cut

variable {k : ℝ} {𝒩 : Set Nest} {Ω : Type} [MeasurableSpace Ω] {U : Window} {m : ℂ → ℝ} {P : Measure Ω}
  {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray}

/-- **One cut**, for a fixed region, side, stage, rational point and fixed cut times. -/
theorem ae_cutSeen (hk : flowing k) (hL : GateLand k) (hF : N28_2P7.GateFirst k) (hA : GateAhead k)
    (h𝒩 : 𝒩.Countable) (hv𝒩 : ∀ N ∈ 𝒩, N.valid) (hp : Dom U m) (hO : OrdinaryFamily (.proper U m) k P z θ h γ)
    {D : Set ℂ} (hD : D ∈ regions) (hDb : Bornology.IsBounded D) (hDU : closure D ⊆ points U) (e : Side)
    (S₀ : Fin 2 → ℝ) (n : ℕ) (q : ℂ) : ∀ᵐ x ∂P, CutSeen 𝒩 k (h x) z θ (γ x) D e S₀ n q := by
  obtain ⟨Φ, t, a, hΦm, hΦ, h1⟩ := N28_2P6.chart_cut_rec hk hp hO (regions_open hD) hDb (regions_compl hD) hDU n
    S₀ q (s := e.sign) (by cases e <;> simp [Side.sign])
  have h2 := h1 (fun r c => {h₀ | GateNice 𝒩 k (ang θ c 0) (ang θ c 1) e (pre (Φ r))
    (fun i => back (Φ r) (ratC i)) h₀}) fun c => by
      have hP : IsProbabilityMeasure P := hO.2.2.1
      exact ae_nice hk hL hF hA h𝒩 hv𝒩 _ hΦm (fun r => (hΦ r).1) (fun r => (hΦ r).2) _ _ e
  exact h2.mono fun x hx => ⟨_, _, _, (hΦ _).1, (hΦ _).2, hx⟩

/-- All cuts at rational times, in all bounded regions of the list, at once. -/
theorem ae_cutSeen_all (hk : flowing k) (hL : GateLand k) (hF : N28_2P7.GateFirst k) (hA : GateAhead k)
    (h𝒩 : 𝒩.Countable) (hv𝒩 : ∀ N ∈ 𝒩, N.valid) (hp : Dom U m) (hO : OrdinaryFamily (.proper U m) k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ D ∈ regions, Bornology.IsBounded D → closure D ⊆ points U → ∀ (s₀ t₀ : ℚ) (n : ℕ) (q : ℚ × ℚ)
      (e : Side), CutSeen 𝒩 k (h x) z θ (γ x) D e ![(s₀ : ℝ), t₀] n (rq q) := by
  refine (ae_ball_iff countable_regions).2 fun D hD => ?_
  by_cases hDb : Bornology.IsBounded D
  swap
  · exact ae_of_all _ fun x h1 => absurd h1 hDb
  by_cases hDU : closure D ⊆ points U
  swap
  · exact ae_of_all _ fun x _ h1 => absurd h1 hDU
  have h1 : ∀ᵐ x ∂P, ∀ (s₀ t₀ : ℚ) (n : ℕ) (q : ℚ × ℚ) (e : Side),
      CutSeen 𝒩 k (h x) z θ (γ x) D e ![(s₀ : ℝ), t₀] n (rq q) := by
    refine ae_all_iff.2 fun s₀ => ae_all_iff.2 fun t₀ => ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
    filter_upwards [ae_cutSeen hk hL hF hA h𝒩 hv𝒩 hp hO hD hDb hDU .left ![(s₀ : ℝ), t₀] n (rq q),
      ae_cutSeen hk hL hF hA h𝒩 hv𝒩 hp hO hD hDb hDU .right ![(s₀ : ℝ), t₀] n (rq q)] with x h2 h3 e
    cases e
    exacts [h2, h3]
  exact h1.mono fun x hx _ _ => hx

end Cut

/-- **Almost surely every frame of two ordinary rays is seen in the reference gate from both sides.** -/
theorem ae_seen {k : ℝ} (hk : flowing k) (hL : GateLand k) (hF : N28_2P7.GateFirst k) (hA : GateAhead k) :
    SeenAll k := by
  intro 𝒩 h𝒩 hv𝒩 Ω _ U m P z θ h γ hp hO
  have hsam := fun i => hO.2.2.2.2.1 i
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around U (z i)) (γ x i) :=
    ae_all_iff.2 fun i => N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hO.1)
      (show (Seed.flow k 0 0).q < 4 from hO.1.2) hO.2.1 (hsam i)
  have hnew : ∀ᵐ x ∂P, ∀ (n : ℕ) (i : Fin 2) (s : ℚ), s ≤ (γ x i n).exitTime (exhauster (around U (z i)) n) →
      New (γ x i n) s := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
    obtain ⟨Ψ, _, h1⟩ := stage_facts hk hp (hsam i) n s
    exact h1.mono fun x hx => hx.2.2.2.1
  filter_upwards [hfine, hnew, ae_cutSeen_all hk hL hF hA h𝒩 hv𝒩 hp hO] with x h1 h2 h3
  intro a c D₀ hD hDb hDU s₀ s₁ t₀ t₁ hfr e
  set S₀ : Fin 2 → ℝ := ![(s₀ : ℝ), t₀] with hS₀
  set S₁ : Fin 2 → ℝ := ![(s₁ : ℝ), t₁] with hS₁
  have h01 : ∀ i, S₀ i < S₁ i := Fin.forall_fin_two.2 ⟨hfr.lt, hfr.lt'⟩
  obtain ⟨n, hn, hDn⟩ := N27_3K12.exists_stage (k := k) (θ := θ) h1 hDb hDU (S₁ := S₁)
    (Fin.forall_fin_two.2 ⟨hfr.mem, hfr.mem'⟩)
  have hN : ∀ i, New (γ x i n) (S₀ i) := Fin.forall_fin_two.2
    ⟨h2 n 0 s₀ ((h01 0).le.trans (hn 0)), h2 n 1 t₀ ((h01 1).le.trans (hn 1))⟩
  obtain ⟨q, hP, harc⟩ := N27_3K12.ported_of_frm (k := k) (θ := θ) h1 (regions_open hD) hDU (S₀ := S₀) (S₁ := S₁)
    hfr hn (fun i => (h1 i).walks.geo n) hN
  have hread : ∀ i, ∀ u ≤ S₁ i, (Passage.ray U (z i) (γ x i) k (θ i)).pos u = (γ x i n).η u + z i := fun i u hu =>
    N27_3K12.pos_read (h1 i) (hu.trans (hn i))
  have hinjA : ∀ i, InjOn (Passage.ray U (z i) (γ x i) k (θ i)).pos (Icc (S₀ i) (S₁ i)) :=
    Fin.forall_fin_two.2 ⟨hfr.inj, hfr.inj'⟩
  have hinj : ∀ i, InjOn (γ x i n).η (Icc (S₀ i) (S₁ i)) := fun i u hu v hv he =>
    hinjA i hu hv (by rw [hread i u hu.2, hread i v hv.2, he])
  obtain ⟨Φ, t, b, hd, hi, h4⟩ := h3 D₀ hD hDb hDU s₀ t₀ n q e
  obtain ⟨hB, h5⟩ := h4 S₁ h01 hn hDn hinj hP harc
  have hr : ∀ i, hul (z i) (S₀ i, (γ x i n).absolute (S₀ i)) =
      (Passage.ray U (z i) (γ x i) k (θ i)).earlier (S₀ i) := fun i =>
    N27_3K12.hul_eq (h1 i) ((h01 i).le.trans (hn i))
  have hcl : ∀ i, IsClosed (hul (z i) (S₀ i, (γ x i n).absolute (S₀ i))) := fun i => by
    rw [hr i]; exact N28_2Fin.isClosed_earlier
  have hsub : chamber D₀ z (fun i => (S₀ i, (γ x i n).absolute (S₀ i))) (rq q) ⊆ D₀ :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  have harcs : ∀ i, (Passage.ray U (z i) (γ x i) k (θ i)).pos '' Ioc (S₀ i) (S₁ i) ⊆ Φ '' H := by
    rintro i _ ⟨u, hu, rfl⟩
    rw [hB.image_eq, hread i u hu.2]
    exact harc i u hu
  refine ⟨Φ, hd, hi, ?_, fun w hw => hDU (subset_closure (hsub (hB.mapsTo hw))), harcs 0, harcs 1,
    fun L hL hLc => ?_⟩
  · rw [hB.image_eq]
    exact ((regions_open hD).sdiff ((hcl 0).union (hcl 1))).connectedComponentIn
  · obtain ⟨l, Ob, h₀, c1, c2, c3, -, c5, c6, -, c8, c9⟩ := h5 L hL hLc
    obtain ⟨τ₀, hτ₀⟩ := c9 0
    obtain ⟨τ₁, hτ₁⟩ := c9 1
    exact ⟨ang θ l 0, ang θ l 1, ⟨Ob, Φ, t, b⟩, h₀, τ₀, τ₁, l 0, l 1, rfl, c2, c3, c5, ⟨hi, hd.continuousOn, c6⟩, c8,
      hτ₀, hτ₁, c1⟩

end IGBlueprint.Lib.N28_2P11
