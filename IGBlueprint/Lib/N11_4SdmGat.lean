import IGBlueprint.Lib.N11_4SdmStg

/-! # Node 11.4, the middle of a walk: one stroke in the three gates

`Setup`: what the parts give for one copy. `three`: the law of a stroke has the log density `γ 0 + γ 1 + γ 2` to the reference stroke, and almost all
strokes are good in all gates which are used. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.Wid (Tall Hh)

variable {A : Scheme}

/-- What the parts give for one copy. -/
structure Setup [Tall] (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ) (C : Fin 3 → Pt → Comparison 1) (T : Fin 4 → Pt → Measure Curve)
    (Rf : Kernel (Ref × Curve) Curve) (r : Rule Ref) (b : Back r) (St : Kernel (Env × Curve) Curve) (E : Set Env)
    (V : Set (Env × Curve)) (Gs : Set ((Env × Curve) × Curve)) (S : Env × Curve → Pt) (n : ℕ) (F : Set (Ref × Curve)) : Prop where
  hH : Hh * min δ 1 = 1
  hδ : 0 < δ
  hB : 0 < B
  hk : ordinary Φ.k
  near : SeenNear
  pair : PairStep
  fac : FacFullR
  cap : CapOK Φ N₀ B₀ N B δ H C T Rf
  chn : ChainOK Φ N₀ B₀ r b St E V Gs S n F
  car : Carried Φ N₀ B₀ H

theorem BorelPt.mono {Z : Type} [MeasurableSpace Z] {V W : Set Z} {S : Z → Pt} (h : BorelPt V S) (hW : W ⊆ V) : BorelPt W S := by
  obtain ⟨⟨c, c1, c2⟩, ⟨w, w1, w2⟩, f, f1, f2⟩ := h
  exact ⟨⟨c, c1, fun q hq => c2 q (hW hq)⟩, ⟨w, w1, fun q hq => w2 q (hW hq)⟩, f, f1, fun q hq => f2 q (hW hq)⟩

namespace Setup
variable [Tall] {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {C : Fin 3 → Pt → Comparison 1} {T : Fin 4 → Pt → Measure Curve}
  {Rf : Kernel (Ref × Curve) Curve} {r : Rule Ref} {b : Back r} {St : Kernel (Env × Curve) Curve} {E : Set Env}
  {V : Set (Env × Curve)} {Gs : Set ((Env × Curve) × Curve)} {S : Env × Curve → Pt} {n : ℕ} {F : Set (Ref × Curve)}
  (h : Setup Φ N₀ B₀ N B δ H C T Rf r b St E V Gs S n F)

variable (Φ r) in
/-- The states in which the gate `j` is used. -/
def used (j : Fin 3) : Set (Env × Curve) := {z | j = 0 → Boxed Φ.i Φ.a Φ.u ∧ z.2 = r.ini (see z.1)}

omit [Tall] in
theorem meas_used (j : Fin 3) : MeasurableSet (used Φ r j) := by
  by_cases h0 : j = 0
  · by_cases h1 : Boxed Φ.i Φ.a Φ.u
    · have : used Φ r j = {z | z.2 = r.ini (see z.1)} := by ext z; simp [used, h0, h1]
      rw [this]
      exact measurableSet_eq_fun measurable_snd (r.mini.comp (meas_see.comp measurable_fst))
    · have : used Φ r j = ∅ := by ext z; simp [used, h0, h1]
      rw [this]; exact MeasurableSet.empty
  · have : used Φ r j = univ := by ext z; simp [used, h0]
    rw [this]; exact MeasurableSet.univ

include h

theorem act_iff {z : Env × Curve} (hz : z ∈ V) (j : Fin 3) : Act j (S z) ↔ z ∈ used Φ r j :=
  imp_congr_right fun _ => (h.chn.ini z.1 z.2 hz).1

theorem rf_eq {z : Env × Curve} (hz : z ∈ V) : (S z).rf Φ = (see z.1, z.2) := by
  obtain ⟨-, -, -, -, h1, h2⟩ := h.chn.ready z hz
  unfold Pt.rf
  rw [h1, h2]

/-- One gate. -/
theorem one (j : Fin 3) : ∃ (γ : (Env × Curve) × Curve → ℝ) (G : Set ((Env × Curve) × Curve)), Measurable γ ∧ Ana G ∧
    (∀ y ∈ G, ∃ KK, Fk Φ.k δ (C j (S y.1)) y.2 (-γ y) KK) ∧ (∀ y, y.1 ∉ used Φ r j → γ y = 0) ∧
    ∀ q ∈ V, q ∈ used Φ r j → T j.castSucc (S q) = weight (T j.succ (S q)) (fun σ => Real.exp (γ (q, σ))) ∧ ∀ᵐ σ ∂T j.castSucc (S q), (q, σ) ∈ G := by
  have aV : Ana (V ∩ used Φ r j) := h.chn.aV.inter (meas_used j).ana
  have rdy : ∀ q ∈ V ∩ used Φ r j, Ready Φ N₀ B₀ (S q) ∧ (S q).μ ≠ .idle := fun q hq => ⟨(h.chn.ready q hq.1).2.2.1, (h.chn.ready q hq.1).2.2.2.1⟩
  have act : ∀ q ∈ V ∩ used Φ r j, Act j (S q) := fun q hq => (h.act_iff hq.1 j).2 hq.2
  obtain ⟨hF, ⟨Lw, fin, hL⟩, ph, rd, mp, mr, hp⟩ := h.cap.borel (Env × Curve) _ S aV (h.chn.borel.mono inter_subset_left) rdy j act
  obtain ⟨γ, G, mg, aG, h1, h2⟩ := gate_stage h.hH h.hδ (@h.fac) h.hk h.hB aV (C := fun q => C j (S q))
    (fun q hq => h.cap.valid _ (rdy q hq).1 j (act q hq)) hF fin hL mp mr hp
  refine ⟨(Prod.fst ⁻¹' used Φ r j).indicator γ, G, mg.indicator (measurable_fst (meas_used j)), aG, fun y hy => ?_, fun y hy => indicator_of_notMem (show y ∉ Prod.fst ⁻¹' used Φ r j from hy) _,
    fun q hq hu => ?_⟩
  · obtain ⟨h3, KK, h4⟩ := h1 y hy
    rw [indicator_of_mem (show y ∈ Prod.fst ⁻¹' used Φ r j from h3.2)]
    exact ⟨KK, h4⟩
  · obtain ⟨e0, e1⟩ := (h.cap.law _ (rdy q ⟨hq, hu⟩).1 (rdy q ⟨hq, hu⟩).2).2.2.2 j (act q ⟨hq, hu⟩)
    obtain ⟨h3, h4⟩ := h2 q ⟨hq, hu⟩
    rw [e0, e1]
    refine ⟨h3.trans (congrArg _ (funext fun σ => ?_)), h4⟩
    rw [indicator_of_mem (show (q, σ) ∈ Prod.fst ⁻¹' used Φ r j from hu)]

/-- **The three gates.** -/
theorem three : ∃ (γ : Fin 3 → (Env × Curve) × Curve → ℝ) (G : Set ((Env × Curve) × Curve)), (∀ j, Measurable (γ j)) ∧ Ana G ∧ G ⊆ Gs ∧
    (∀ y ∈ G, ∀ j, y.1 ∈ used Φ r j → ∃ KK, Fk Φ.k δ (C j (S y.1)) y.2 (-γ j y) KK) ∧ (∀ j y, y.1 ∉ used Φ r j → γ j y = 0) ∧
    ∀ q ∈ V, St q = weight (Rf (see q.1, q.2)) (fun σ => Real.exp (∑ j, γ j (q, σ))) ∧ ∀ᵐ σ ∂(Rf (see q.1, q.2)), (q, σ) ∈ G := by
  choose γ G mg aG h1 h2 h3 using h.one
  have aG' : Ana (⋂ j, (G j ∪ Prod.fst ⁻¹' (used Φ r j)ᶜ)) := Ana.iInter fun j => ana_or (aG j) (measurable_fst (meas_used j).compl)
  refine ⟨γ, Gs ∩ ⋂ j, (G j ∪ Prod.fst ⁻¹' (used Φ r j)ᶜ), mg, h.chn.aG.inter aG', inter_subset_left, fun y hy j hj => ?_, h2, fun q hq => ?_⟩
  · exact ((mem_iInter.1 hy.2 j).resolve_right fun h => h hj) |> h1 j y
  · obtain ⟨-, -, rdy, ni, -⟩ := h.chn.ready q hq
    obtain ⟨t0, t1, t3, -⟩ := h.cap.law _ rdy ni
    rw [h.rf_eq hq] at t3
    have mq : ∀ j, Measurable fun σ => γ j (q, σ) := fun j => (mg j).comp measurable_prodMk_left
    have m12 : Measurable fun σ => γ 1 (q, σ) + γ 2 (q, σ) := (mq 1).add (mq 2)
    have m02 : Measurable fun σ => γ 0 (q, σ) + (γ 1 (q, σ) + γ 2 (q, σ)) := (mq 0).add m12
    have u1 : q ∈ used Φ r 1 := fun h => absurd h (by decide)
    have u2 : q ∈ used Φ r 2 := fun h => absurd h (by decide)
    obtain ⟨a1, b1⟩ := h3 1 q hq u1
    obtain ⟨a2, b2⟩ := h3 2 q hq u2
    change T 1 (S q) = weight (T 2 (S q)) _ at a1
    change T 2 (S q) = weight (T 3 (S q)) _ at a2
    change ∀ᵐ σ ∂T 1 (S q), _ at b1
    change ∀ᵐ σ ∂T 2 (S q), _ at b2
    -- the gate `0`
    have a0 : T 0 (S q) = weight (T 1 (S q)) (fun σ => Real.exp (γ 0 (q, σ))) ∧ ∀ᵐ σ ∂T 0 (S q), (q, σ) ∈ G 0 ∪ Prod.fst ⁻¹' (used Φ r 0)ᶜ := by
      by_cases hu : q ∈ used Φ r 0
      · obtain ⟨a, b⟩ := h3 0 q hq hu
        exact ⟨a, b.mono fun σ hσ => Or.inl hσ⟩
      · refine ⟨?_, ae_of_all _ fun σ => Or.inr hu⟩
        have nf : (S q).μ ≠ .fresh := fun hf => hu ((h.act_iff hq 0).1 fun _ => hf)
        have e : (fun σ => Real.exp (γ 0 (q, σ))) = fun _ => 1 := funext fun σ => by rw [h2 0 _ hu, Real.exp_zero]
        rw [e, ← t1 nf]
        unfold weight
        simp
    obtain ⟨a0, b0⟩ := a0
    rw [t3] at a2
    have s1 := a1
    rw [a2, weight_weight (mq 2) (mq 1)] at s1
    have s0 := a0
    rw [s1, weight_weight m12 (mq 0)] at s0
    have gs := h.chn.full q hq
    rw [← t0, s0, ae_weight m02] at gs
    rw [s0, ae_weight m02] at b0
    rw [s1, ae_weight m12] at b1
    rw [a2, ae_weight (mq 2)] at b2
    refine ⟨?_, ?_⟩
    · rw [h.chn.stroke q hq, ← t0, s0]
      congr 1
      funext σ
      rw [Fin.sum_univ_three, add_assoc]
    · filter_upwards [gs, b0, b1, b2] with σ g0 g1 g2 g3
      refine ⟨g0, mem_iInter.2 fun j => ?_⟩
      fin_cases j
      exacts [g1, Or.inl g2, Or.inl g3]

end Setup

end IGBlueprint.Lib.N11_4Sdm
