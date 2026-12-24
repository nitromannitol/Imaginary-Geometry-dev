import IGBlueprint.Lib.N11_4SchLeg

/-! # Node 11.4, the middle of a walk: the assembly of `ChainPart`

`Setup`: what the parts give for one strand. `Setup.live`: almost every path of the rule is a path of the chain, and where a stroke begins there is a state.
`chainPart_of`: **`ChainPart AdmUsedK i k p` from the parts of `N11_4SchPar`**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref see meas_see Rule Ready Stroke Follow BorelPt Over strokeLaw ChainOK ChainPart wal wnd ana_or ae_bind_ana)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd res_dummy)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY view_good)
open Strand (Based)

variable {A : Scheme}

/-- What the parts give for one strand. -/
structure Setup (Φ : Strand A) (n : ℕ) (B : ℝ) (N₀ : ℕ) (B₀ : ℝ) (G : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap)
    (f : View × Sph → Sph) (r : Rule Ref) (F : Set (Ref × Curve)) (S : Env × Curve → Pt) (Gs : Set ((Env × Curve) × Curve))
    (St : Kernel (Env × Curve) Curve) : Prop where
  fam : Fam Φ n B G w φ f
  aL : Ana (liveS Φ G w φ)
  aE : Ana (envS Φ G w φ)
  rule : RuleOK Φ G w φ r F
  aH : Ana {q : Env × Curve | q.1 ∈ envS Φ G w φ ∧ ∃ j, Hist Φ r q.1 j q.2}
  sel : ∀ q ∈ liveS Φ G w φ, LiveAt Φ w φ q (S q)
  ready : ∀ q ∈ liveS Φ G w φ, Ready Φ N₀ B₀ (S q)
  ker : ∀ z ∈ ptS Φ G w φ r, St z = strokeLaw Φ (S z)
  aG : Ana Gs
  arcs : ∀ q ∈ Gs, q.1 ∈ ptS Φ G w φ r ∧ Stroke Φ (S q.1) q.2 ∧ Whole Φ w φ q.1 q.2
  full : ∀ z ∈ ptS Φ G w φ r, ∀ᵐ σ ∂strokeLaw Φ (S z), (z, σ) ∈ Gs
  first : ¬Boxed Φ.i Φ.a Φ.u → ∀ x y w φ r₀ r₁, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → 0 ≤ r₀ →
    fp (sd Φ) φ r₀ ∈ Φ.W Φ.a → (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) → Stop Φ w φ r₀ r₁ → fp (sd Φ) φ r₁ ∉ Φ.V Φ.b →
    let u := Φ.front (leg (sd Φ) φ 0 r₀)
    Keep Φ y u (leg (sd Φ) φ r₀ r₁) → ∃ z, Live Φ w φ x y u (leg (sd Φ) φ r₀ r₁) z
  next : ∀ x y w φ u m z σ r₀ r₁, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → Live Φ w φ x y u m z →
    Stroke Φ z σ → Rests Φ w φ (way u (m.join σ)) → (Boxed Φ.i Φ.a Φ.u → N11_4Sdj.ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) (way u (m.join σ))) →
    0 ≤ r₀ → fp (sd Φ) φ r₀ = σ.finish → Stop Φ w φ r₀ r₁ → fp (sd Φ) φ r₁ ∉ Φ.V Φ.b →
    let m' := (m.join σ).join (leg (sd Φ) φ r₀ r₁)
    Keep Φ y u m' → ∃ z', Live Φ w φ x y u m' z'

section
variable {Φ : Strand A} {n : ℕ} {B : ℝ} {N₀ : ℕ} {B₀ : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap}
  {f : View × Sph → Sph} {r : Rule Ref} {F : Set (Ref × Curve)} {S : Env × Curve → Pt} {Gs : Set ((Env × Curve) × Curve)}
  {St : Kernel (Env × Curve) Curve}

theorem not_idle {q : Env × Curve} {z : Pt} (h : LiveAt Φ w φ q z) : z.μ ≠ .idle := by
  rcases h.mode with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact fun h => by cases h

/-- A stroke from a live point is a `Cut`. -/
theorem Setup.cut (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {q : Env × Curve} (hq : q ∈ liveS Φ G w φ) {σ : Curve} (hs : Stroke Φ (S q) σ) :
    Cut Φ (resX q.1.1) (resY Φ.i q.1.1) q.1.2 q.2 σ := by
  have h := H.sel q hq
  have := stroke_cut (H.ready q hq) (not_idle h) hs
  obtain ⟨e1, e2, e3, e4⟩ := h.env
  rwa [e1, e2, e3, e4] at this

theorem Setup.bd (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {v : View} (hv : v ∈ goodV Φ G) : Bd Φ (w v) (φ v) n B (resX v) (resY Φ.i v) :=
  (H.fam.bed v hv).1

theorem Setup.hist (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {q : Env × Curve} (hq : q ∈ ptS Φ G w φ r) {σ : Curve} (hs : Stroke Φ (S q) σ) :
    ∃ j, Hist Φ r q.1 j q.2 ∧ q.2.finish ∉ Φ.V Φ.b ∧ Keep Φ (resY Φ.i q.1.1) q.1.2 q.2 ∧ Cut Φ (resX q.1.1) (resY Φ.i q.1.1) q.1.2 q.2 σ ∧
      Hist Φ r q.1 (j + 1) (r.nx ((see q.1, q.2), σ)) := by
  obtain ⟨h1, h2, h3, j, h4⟩ := hq
  obtain ⟨h5, h6⟩ := (H.rule.live q.1 h2 j q.2 h4).1 h3
  exact ⟨j, h4, h5, h6, H.cut h1 hs, .succ j q.2 σ h4 h5 h6 (H.cut h1 hs)⟩

/-- The state at the beginning. -/
theorem Setup.start (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {y : Env} (hy : y ∈ envS Φ G w φ) (hl : (see y, r.ini (see y)) ∈ r.Lv) :
    (y, r.ini (see y)) ∈ ptS Φ G w φ r := by
  refine ⟨?_, hy, hl, 0, .zero⟩
  by_cases hb : Boxed Φ.i Φ.a Φ.u
  · rw [H.rule.box hb y]; exact hy.2.1 hb
  · obtain ⟨r₀, h0, hW, hf, hu⟩ := hy.2.2 hb
    obtain ⟨r₁, hs, e⟩ := H.rule.free hb y hy r₀ h0 hW hf
    obtain ⟨h5, h6⟩ := (H.rule.live y hy 0 _ .zero).1 hl
    have D := H.bd hy.1
    rw [e, (leg_facts (sd Φ) (lane_of hy.1.1.1 D.bed).chart.2 r₀ r₁).2.1] at h5
    rw [e] at h6
    have := H.first hb (resX y.1) (resY Φ.i y.1) (w y.1) (φ y.1) r₀ r₁ hy.1.1 hy.1.2.1 (res_dummy y.1) D h0 hW hf hs h5
    simp only [hu] at this
    refine ⟨hy.1, ?_⟩
    rw [e]
    exact this h6

/-- The state after a stroke. -/
theorem Setup.step (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {q : Env × Curve} {σ : Curve} (hq : (q, σ) ∈ Gs)
    (hl : (see q.1, r.nx ((see q.1, q.2), σ)) ∈ r.Lv) : (q.1, r.nx ((see q.1, q.2), σ)) ∈ ptS Φ G w φ r := by
  obtain ⟨hp, hs, hW⟩ := H.arcs _ hq
  obtain ⟨j, -, -, -, hc, hh⟩ := H.hist hp hs
  have hE := hp.2.1
  refine ⟨⟨hE.1, ?_⟩, hE, hl, j + 1, hh⟩
  obtain ⟨h5, h6⟩ := (H.rule.live q.1 hE _ _ hh).1 hl
  have D := H.bd hE.1
  have ej : (q.2.join σ).finish = σ.finish := N1_1.join_finish _ _ hc.start.symm
  by_cases hV : σ.finish ∈ Φ.V Φ.b
  · rw [H.rule.gate q.1 hE q.2 σ hV, ej] at h5; exact absurd hV h5
  · obtain ⟨-, h7, -⟩ | ⟨h7, -, h8, -⟩ := hc.stop
    · exact absurd h7 hV
    obtain ⟨r₀, r₁, h0, e0, hst, e⟩ := H.rule.foot q.1 hE q.2 σ h7 h8
    have lf := leg_facts (sd Φ) (lane_of hE.1.1.1 D.bed).chart.2 r₀ r₁
    rw [e] at h5 h6 ⊢
    rw [N1_1.join_finish _ _ (ej.trans (e0.symm.trans lf.1.symm)), lf.2.1] at h5
    exact H.next (resX q.1.1) (resY Φ.i q.1.1) (w q.1.1) (φ q.1.1) q.1.2 q.2 (S q) σ r₀ r₁ hE.1.1 hE.1.2.1 (res_dummy _) D (H.sel q hp.1) hs
      (hW.rest.resolve_left hV) hW.thin h0 e0 hst h5 h6

theorem Setup.aV (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) : Ana (ptS Φ G w φ r) := by
  have m : Measurable fun q : Env × Curve => (see q.1, q.2) := (meas_see.comp measurable_fst).prodMk measurable_snd
  refine (congrArg Ana (Set.ext fun q => ?_)).mp (H.aL.inter (H.aH.inter (m r.mLv).ana))
  exact ⟨fun h => ⟨h.1, h.2.1.1, h.2.2, h.2.1.2⟩, fun h => ⟨h.1, ⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩⟩

/-- The paths of the chain which have a state where a stroke begins. -/
def okS (Φ : Strand A) (G : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap) (r : Rule Ref) (y : Env) : Set Curve :=
  {m | (∃ j', Hist Φ r y j' m) ∧ ((see y, m) ∈ r.Lv → (y, m) ∈ ptS Φ G w φ r)}

theorem Setup.aOk (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {y : Env} (hy : y ∈ envS Φ G w φ) : Ana (okS Φ G w φ r y) := by
  have m1 : Measurable fun m : Curve => (y, m) := measurable_prodMk_left
  have m2 : Measurable fun m : Curve => (see y, m) := measurable_prodMk_left
  refine (congrArg Ana (Set.ext fun m => ?_)).mp ((H.aH.preimage m1).inter (ana_or (H.aV.preimage m1) (m2 r.mLv).compl))
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h1, fun h3 => h2.resolve_right fun h4 => h4 h3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hy, h1⟩, ?_⟩
    by_cases h3 : (see y, m) ∈ r.Lv
    · exact Or.inl (h2 h3)
    · exact Or.inr h3

theorem Setup.okNx (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {y : Env} {m σ : Curve} (hσ : ((y, m), σ) ∈ Gs) :
    r.nx ((see y, m), σ) ∈ okS Φ G w φ r y := by
  have h1 := H.arcs ((y, m), σ) hσ
  have h2 := H.hist (q := (y, m)) (σ := σ) h1.1 h1.2.1
  obtain ⟨j', -, -, -, -, h⟩ := h2
  exact ⟨⟨j' + 1, h⟩, fun hl' => H.step (q := (y, m)) (σ := σ) hσ hl'⟩

theorem Setup.one [IsFiniteKernel St] (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {y : Env} (hy : y ∈ envS Φ G w φ) {m : Curve}
    (hm : m ∈ okS Φ G w φ r y) : ∀ᵐ m' ∂(r.pull see meas_see).step St (y, m), m' ∈ okS Φ G w φ r y := by
  by_cases hl : (see y, m) ∈ r.Lv
  · have hV := hm.2 hl
    have e : (r.pull see meas_see).step St (y, m) = (strokeLaw Φ (S (y, m))).map fun σ => r.nx ((see y, m), σ) := by
      rw [← H.ker _ hV]
      exact (r.pull see meas_see).step_live St (z := (y, m)) hl
    have m0 : Measurable fun σ : Curve => r.nx ((see y, m), σ) := r.mnx.comp measurable_prodMk_left
    have : IsFiniteMeasure (strokeLaw Φ (S (y, m))) := by rw [← H.ker _ hV]; infer_instance
    rw [e]
    refine ae_map_ana m0 (H.aOk hy) ((H.full (y, m) hV).mono fun σ hσ => H.okNx hσ)
  · have e : (r.pull see meas_see).step St (y, m) = 0 := (r.pull see meas_see).step_dead St (z := (y, m)) hl
    rw [e]
    exact ae_zero.symm ▸ Filter.eventually_bot

/-- **Almost every path of the rule** is a path of the chain, and where a stroke begins there is a state. -/
theorem Setup.live [IsFiniteKernel St] (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {y : Env} (hy : y ∈ envS Φ G w φ) : ∀ j,
    ∀ᵐ m ∂(r.pull see meas_see).run St j y, m ∈ okS Φ G w φ r y
  | 0 => by
    have e1 : (r.pull see meas_see).run St 0 y = Measure.dirac (r.ini (see y)) := Kernel.deterministic_apply _ _
    rw [e1]
    have h0 : ∀ᵐ m ∂Measure.dirac (r.ini (see y)), m = r.ini (see y) := (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).2 rfl
    refine h0.mono fun m hm => ?_
    rw [hm]
    exact ⟨⟨0, .zero⟩, fun hl => H.start hy hl⟩
  | j + 1 => ae_bind_ana (μ := (r.pull see meas_see).run St j y) (K := fun m => (r.pull see meas_see).step St (y, m))
      (((r.pull see meas_see).step St).measurable.comp measurable_prodMk_left) (fun B hB => (r.pull see meas_see).run_succ_set St j y hB) (H.aOk hy)
      ((H.live hy j).mono fun m hm => H.one hy hm)

/-- The first path is a part of every later one. -/
theorem Setup.ini (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {y : Env} (hy : y ∈ envS Φ G w φ) {j : ℕ} {m : Curve} (h : Hist Φ r y j m) :
    (r.ini (see y)).Prefix m := by
  induction h with
  | zero => exact N10_6.prefix_refl _
  | succ j m σ _ _ _ hc ih =>
    refine StrongMarkov.prefix_trans ih ?_
    by_cases hV : σ.finish ∈ Φ.V Φ.b
    · rw [H.rule.gate y hy m σ hV]
      exact N10_9Fin.prefix_join hc.start.symm
    · obtain ⟨-, h7, -⟩ | ⟨h7, -, h8, -⟩ := hc.stop
      · exact absurd h7 hV
      obtain ⟨r₀, r₁, h0, e0, hst, e⟩ := H.rule.foot y hy m σ h7 h8
      have lf := leg_facts (sd Φ) (lane_of hy.1.1.1 (H.bd hy.1).bed).chart.2 r₀ r₁
      rw [e]
      exact StrongMarkov.prefix_trans (N10_9Fin.prefix_join hc.start.symm)
        (N10_9Fin.prefix_join ((N1_1.join_finish _ _ hc.start.symm).trans (e0.symm.trans lf.1.symm)))

end

end IGBlueprint.Lib.N11_4Sch
