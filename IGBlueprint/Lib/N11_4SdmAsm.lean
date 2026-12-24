import IGBlueprint.Lib.N11_4SdmEnd

/-! # Node 11.4, the middle of a walk: the assembly

`midTele_of`: `MidTele` from `CapWish`, `ChainPart`, `SeenPart` (the walk) and `SeenNear`, `PairStep`, `FacFullR` (11.1). `midPartA_of`: the part
`MidPartA` of the walks. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.Wid (Tall Hh)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row)
open Strand (Based)

variable {A : Scheme}

/-- No stages. -/
def noTele : Tele where
  r := ⟨fun _ => default, ∅, fun _ => default, measurable_const, MeasurableSet.empty, measurable_const⟩
  b := ⟨fun _ => default, fun _ => 0, measurable_const, measurable_const, fun _ => rfl⟩
  A := 0
  R := 0
  finA := inferInstance
  finR := inferInstance
  n := 3
  gam := fun _ _ => 0
  mgam := fun _ => measurable_const
  E := ∅
  aE := MeasurableSet.empty.ana
  V := ∅
  Gs := ∅
  aV := MeasurableSet.empty.ana
  aG := MeasurableSet.empty.ana
  N := 0
  F := ∅
  mF := MeasurableSet.empty
  Ω := Unit
  mΩ := inferInstance
  mu := fun _ _ _ => 0

/-- **The stages of one copy.** -/
theorem tele_of [Tall] {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {C : Fin 3 → Pt → Comparison 1} {T : Fin 4 → Pt → Measure Curve}
    {Rf : Kernel (Ref × Curve) Curve} {r : Rule Ref} {b : Back r} {St : Kernel (Env × Curve) Curve} {E : Set Env}
    {V : Set (Env × Curve)} {Gs : Set ((Env × Curve) × Curve)} {S : Env × Curve → Pt} {n : ℕ} {F : Set (Ref × Curve)}
    (h : Setup Φ N₀ B₀ N B δ H C T Rf r b St E V Gs S n F) [fR : IsFiniteKernel Rf] [fS : IsFiniteKernel St] {c : ℝ} (hc : PairAt Φ.k δ B N c) (c1 : c ≤ 1) :
    ∃ Q : Tele, Q.n = 3 ∧ Q.Works c ∧ Q.Draws Φ ∧ ∀ R r₀ η : ℝ, 0 < r₀ → Rad Φ H r₀ → 0 < η → NearAt Φ.k δ B N r₀ η → Matched Φ N₀ B₀ H R r₀ → Q.Close Φ R η := by
  obtain ⟨γ, G, mg, aG, sub, good, zero, str⟩ := h.three
  have ex : ∀ y : Env, ∃ z, y ∈ E → (see y, r.ini (see y)) ∈ F → Ready Φ N₀ B₀ z ∧ z.μ = .idle ∧ z.env Φ = y ∧ z.m = r.ini (see y) ∧
      Over Φ z.y y.2 z.m := fun y => by
    by_cases hy : y ∈ E ∧ (see y, r.ini (see y)) ∈ F
    · obtain ⟨z, hz⟩ := h.chn.idle y hy.1 hy.2
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨⟨default, default, .idle, default, default, default⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hy⟩
  choose I hI using ex
  have P : Pick Φ N₀ B₀ N B δ H C T Rf r b St E V Gs S n F I γ G := ⟨h, sub, good, zero, hI⟩
  let Q : Tele := ⟨r, b, St, Rf, fS, fR, 3, γ, mg, E, h.chn.aE, V, G, h.chn.aV, aG, n, F, h.chn.mF, Row 1, inferInstance, muOf Φ δ C r b V S I γ⟩
  refine ⟨Q, rfl, ⟨fun j t z => ?_, P.reads, fun y hy hF j => P.still hc hy hF j, fun z hz => (str z hz).1, fun z hz => (str z hz).2,
    fun y m σ _ hg hv hl hs j => P.step hg hv hl hs j, fun z hz j => ⟨P.low hc c1 hz.1 hz.2 j false true, P.low hc c1 hz.1 hz.2 j true false⟩⟩,
    ⟨h.chn.law, fun x hx => ?_, fun x hx => ?_⟩, fun R r₀ η h0 hr hη hn hm v v' u m m' g g' hv hM j t => P.close h0 hr hη hn hm g.1 g'.1 g.2 g'.2 hv hM j t⟩
  · show IsProbabilityMeasure (muOf Φ δ C r b V S I γ j t z)
    unfold muOf
    infer_instance
  · filter_upwards [h.chn.live x hx] with y hy
    exact hy.mono fun u hu => hu.1
  · filter_upwards [h.chn.live x hx] with y hy
    exact hy.mono fun u hu => hu.2

theorem ok_mono {Φ : Strand A} {D D' : ℝ} (hD : D ≤ D') (h : Φ.OK D') : Φ.OK D :=
  ⟨hD.trans h.deep, h.compat, h.clear, h.ne, h.tied₀, h.tied₁⟩

theorem h_ge {Φ : Strand A} (hL : 0 ≤ Φ.L) (e : End) : Φ.D ≤ Φ.h e :=
  (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL)).trans (le_max_left (Φ.C.height Φ.L Φ.D false e) (Φ.C.height Φ.L Φ.D true e))

/-- **The middle of the walks in stages.** -/
theorem midTele_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (h₁ : CapWish Adm i k p)
    (h₂ : ChainPart Adm i k p) (h₃ : SeenPart Adm i k p) (h₄ : SeenNear) (h₅ : PairStep) (h₆ : FacFullR) : MidTele Adm i k p := by
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop 0] with L w₁ w₂ w₃ hL A hA J₀ J₁ b₀ b₁ s
  obtain ⟨N₀, B₀, E₁, chn⟩ := w₂ A hA J₀ J₁ b₀ b₁ s
  obtain ⟨N, B, δ, H, E₂, hB, hδ, cap⟩ := w₁ A hA J₀ J₁ b₀ b₁ s N₀ B₀
  obtain ⟨E₃, car, mat⟩ := w₃ A hA J₀ J₁ b₀ b₁ s N₀ B₀ H
  have hd : 0 < min δ 1 := lt_min hδ one_pos
  let _ : Tall := ⟨1 / min δ 1, (one_le_div hd).2 (min_le_right _ _)⟩
  have hH : Hh * min δ 1 = 1 := one_div_mul_cancel hd.ne'
  obtain ⟨c, hc, pr⟩ := obs_pair hH hδ h₅ hk hB N
  have pr' : PairAt k δ B N (min c 1) := fun C C' hC hC' hp hr t t' e e' K K' m m' l l' =>
    ⟨(pr C C' hC hC' hp hr t t' e e' K K' m m' l l').1, (min_le_left _ _).trans (pr C C' hC hC' hp hr t t' e e' K K' m m' l l').2⟩
  have key : ∀ (C : Copy A) (D : ℝ), ∃ Q : Tele, Q.n = 3 ∧ ∀ D₀ D₁ : ℝ, let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK (max E₁ (max E₂ E₃)) → Q.Works (min c 1) ∧ Q.Draws Φ ∧ ∀ R r₀ η : ℝ, 0 < r₀ → Rad Φ H r₀ → 0 < η → NearAt k δ B N r₀ η → Matched Φ N₀ B₀ H R r₀ →
        Q.Close Φ R η := by
    intro C D
    by_cases hx : ∃ D₀ D₁ : ℝ, (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A).OK (max E₁ (max E₂ E₃))
    · obtain ⟨D₀, D₁, ok⟩ := hx
      obtain ⟨r, b, St, fS, E, V, Gs, S, n, F, ch⟩ := chn C D D₀ D₁ (ok_mono (le_max_left _ _) ok)
      obtain ⟨Cs, T, Rf, fR, cp⟩ := cap C D D₀ D₁ (ok_mono ((le_max_left _ _).trans (le_max_right _ _)) ok)
      have cr := car C D D₀ D₁ (ok_mono ((le_max_right _ _).trans (le_max_right _ _)) ok)
      obtain ⟨Q, q1, q2, q3, q4⟩ := tele_of ⟨hH, hδ, hB, hk, h₄, h₅, h₆, cp, ch, cr⟩ pr' (min_le_right _ _)
      refine ⟨Q, q1, fun D₀' D₁' ok' => ?_⟩
      have e₀ : D₀' = D₀ := by
        have a := ok.tied₀.height
        have a' := ok'.tied₀.height
        exact add_right_cancel (a'.symm.trans a)
      have e₁ : D₁' = D₁ := by
        have a := ok.tied₁.height
        have a' := ok'.tied₁.height
        exact add_right_cancel (a'.symm.trans a)
      subst e₀ e₁
      exact ⟨q2, q3, q4⟩
    · exact ⟨noTele, rfl, fun D₀ D₁ ok => absurd ⟨D₀, D₁, ok⟩ hx⟩
  choose Q q1 q2 using key
  refine ⟨min c 1, max E₁ (max E₂ E₃), 3, Q, lt_min hc one_pos, q1, fun C D D₀ D₁ ok => ⟨(q2 C D D₀ D₁ ok).1, (q2 C D D₀ D₁ ok).2.1⟩, fun η hη => ?_⟩
  obtain ⟨R₀, h0, hn⟩ := obs_near hH hδ h₄ hk hB N hη
  -- a radius which contains the gates of one end, and is short of the other end
  obtain ⟨r₀, c1, c2⟩ : ∃ r₀ : ℝ, R₀ ≤ r₀ ∧ 2 * H < r₀ := ⟨max R₀ (2 * H + 1), le_max_left _ _, lt_max_of_lt_right (lt_add_one _)⟩
  have h0 : 0 < r₀ := h0.trans_le c1
  filter_upwards [mat r₀ h0, eventually_ge_atTop (r₀ + 2 * H), eventually_ge_atTop 0] with R hR c3 c4 C D D₀ D₁ Φ ok hcl
  have hr : Rad Φ H r₀ := by
    have a : D ≤ Φ.h Φ.a := h_ge (Φ := Φ) hL _
    have b : D ≤ Φ.h Φ.b := h_ge (Φ := Φ) hL _
    exact ⟨c2, Or.inl (by linarith [hcl.1])⟩
  exact (q2 C D D₀ D₁ ok).2.2 R r₀ η h0 hr hη (hn r₀ c1) (hR C D D₀ D₁ (ok_mono ((le_max_right _ _).trans (le_max_right _ _)) ok) hcl)

/-- **The part `MidPartA` of the walks.** -/
theorem midPartA_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (h₁ : CapWish Adm i k p)
    (h₂ : ChainPart Adm i k p) (h₃ : SeenPart Adm i k p) (h₄ : SeenNear) (h₅ : PairStep) (h₆ : FacFullR) : N11_4Sde.MidPartA Adm i k p :=
  midPartA_of_tele (midTele_of hk h₁ h₂ h₃ h₄ h₅ h₆)

end IGBlueprint.Lib.N11_4Sdm
