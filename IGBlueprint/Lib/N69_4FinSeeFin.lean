import IGBlueprint.Lib.N69_4FinSeeOne
import IGBlueprint.Lib.N69_4FinSeeFla
import IGBlueprint.Lib.N69_4FinSeeTsl
import IGBlueprint.Lib.N69_4FinSeeMea
import IGBlueprint.Lib.N69_1FinPae
import IGBlueprint.Lib.N69_1FinLiv
import IGBlueprint.Lib.N69_3FinTai

/-!
# Node 69.4: `SeedStep`

`toO_same`: the map of a copy is read from the record. `pln_ae`: the picture in the plane. `seed_one`: the statement for one program, by conditioning on the record of
the lower arrival. `seedStep`: `N69_3Fin.SeedStep` for every alphabet, from the strong form of 69.2, `N56_9Fin.Used66_3` and `N69_3Fin.BankStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (cpyN low_window gap_ne Reg gapV chtV Rm Unfold StemGood)
open IGBlueprint.Lib.N69_3Fin (Able way toO toD dat fldO pln low_rdmL copy_path dat_valid Alphabet PoolA Progs Can Strong69_2)
open IGBlueprint.Lib.N65_1Fin (sideWord side_legal)

variable {K : ℝ} {w : Word} {u : ℂ} {D : HitBook} {q : HitProgram}

theorem toO_same {a a' : Arrival} (h : SameRecord.sameSetting a a') (i : ℕ) : toO a i = toO a' i := by
  unfold toO Rm N69_2Fin.gapV N69_2Fin.clsV N69_2Fin.srcV
  rw [SameRecord.stem_eq h, SameRecord.index_eq h, SameRecord.seam_eq h, SameRecord.port_eq h, SameRecord.port_eq h]

/-- **The picture in the plane.** -/
theorem pln_ae (h66 : N56_9Fin.Used66_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {θ : ℝ} (hθ : θ ∈ strictAngles) {G : HField → Curve} {E : Set HField}
    (hG : Eqv (dual K) (sideWord .right (wt (dual K) - dl (dual K) (θ - π)) (dl (dual K) (θ - π) - 2)) G E) :
    ∃ Gc, ∀ᵐ g ∂w.field K, Pln K θ w u (Ts K (θ * chi (dual K)) Gc G E) Gc g := by
  obtain ⟨Gc, hGm, hl⟩ := N69_1Fin.held_law hK.1 hθ
  exact ⟨Gc, N69_1Fin.bnk_ae h66 hK hw hu
    (N69_1Fin.plane_ae (u := u) hK hθ (ts_ae hK.1 hθ hG (hl.mono fun g a => a.1)) hGm (hl.mono fun g a => ⟨a.1, a.2.1⟩))⟩

/-- **The facts which do not use the record.** -/
structure Fct (K : ℝ) (w : Word) (u : ℂ) (D : HitBook) (q : HitProgram) (G Gc : HField → Curve) (E : Set HField) (g : HField) (l : ℝ) (Ψ : SphereMap) : Prop where
  stem : StemGood u (N69_2Fin.low K w u g) (N69_2Fin.stm K w u g) l
  unf : Unfold u (N69_2Fin.low K w u g) (N69_2Fin.stm K w u g) l Ψ
  bank : ∀ s, (geometricBanks K w u g s).precedes (chtV (N69_2Fin.low K w u g) 0 Ψ pole) (chtV (N69_2Fin.low K w u g) 0 Ψ (pt 0)) ∧
    (way D K u (N69_2Fin.low K w u g) 0 (.extreme s)).map (chtV (N69_2Fin.low K w u g) 0 Ψ ∘ exchange) =
      (geometricBanks K w u g s).between (chtV (N69_2Fin.low K w u g) 0 Ψ pole) (chtV (N69_2Fin.low K w u g) 0 Ψ (pt 0))
  path : ∀ p : HitProgram, p = q ∨ (∃ s, p = .extreme s) →
    N42_1Fin.Path (dual K) (dat K (N69_2Fin.low K w u g) 0) (pln D u (N69_2Fin.low K w u g) 0 p) (fldO K (N69_2Fin.low K w u g) 0)
  shape : properShape K w u g (geometricBanks K w u g)
  plane : Pln K q.first w u (Ts K (q.first * chi (dual K)) Gc G E) Gc g
  good : N64_3Fin.Good (dual K) (q.first - π) (w.outerSteps K) (N69_1Fin.ctr u) (centeredOut (dual K) g)

theorem fct_ae (h69 : Strong69_2) (h66 : N56_9Fin.Used66_3) (hBk : N69_3Fin.BankStep) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u)
    (hq : Able q) {G Gc : HField → Curve} {E : Set HField} (hPl : ∀ᵐ g ∂w.field K, Pln K q.first w u (Ts K (q.first * chi (dual K)) Gc G E) Gc g) :
    ∀ᵐ g ∂w.field K, g ∈ Reg K w u → ∃ l Ψ, Fct K w u D q G Gc E g l Ψ := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hgo := N65_4Fin.out_ae w (N64_3Fin.ae_good (θ := q.first - π) hk (N47_2Fin.outerSteps_valid K w) (N69_1Fin.ctr_mem hu))
  have hex : ∀ᵐ g ∂w.field K, ∀ s, _ := ae_all_iff.2 fun s => copy_path hK hw hu D (q := .extreme s) (Or.inr ⟨_, rfl⟩)
  filter_upwards [h69 K w u hK hw hu, genuine_reg h66 hK hw hu, hBk D K w u hK hw hu hD, copy_path hK hw hu D hq, hex,
    (h66 K w u hK hw hu).1.2.2, hPl, hgo] with g a1 a2 a3 a4 a5 a7 a8 a9 hr
  obtain ⟨l, Ψ, α, hC⟩ := a1 (a2 hr)
  refine ⟨l, Ψ, hC.stem, hC.unf, fun s => a3 l Ψ hC.stem hC.unf s 0 (Nat.zero_le _), ?_, a7.1, a8, a9⟩
  rintro p (e | ⟨s, e⟩)
  · rw [e]; exact a4 hr 0 (Nat.zero_le _)
  · rw [e]; exact a5 s hr 0 (Nat.zero_le _)

theorem fct_det {ρ : ℝ} {G Gc : HField → Curve} {E : Set HField} {v : Word} {g : HField} {l : ℝ} {Ψ : SphereMap} (hK : narrow K) (hu : u ∈ H)
    (hG : Eqv (dual K) v G E) (h : Fct K w u D q G Gc E g l Ψ)
    (h0 : toO (N69_2Fin.low K w u g) 0 (pt 0) = pt (N69_2Fin.low K w u g).z) (hq : Able q) (hθ : q.first ∈ strictAngles) (hav : q.avoids D (pt 0))
    (hρ : 0 < ρ) (hf : Flat (dual K) (dat K (N69_2Fin.low K w u g) 0) ρ)
    (hW : Wld K (q.first - π) ρ G E (dat K (N69_2Fin.low K w u g) 0) (fldO K (N69_2Fin.low K w u g) 0)) :
    ((way D K u (N69_2Fin.low K w u g) 0 q).map (toD u (N69_2Fin.low K w u g) 0)).initialAgreement (origin q K w u g) :=
  seed_det hK hu hG h.stem h.unf h0 h.bank h.path hq hθ hav hρ hf hW h.shape h.plane h.good

/-- The data of the first copy at its source, on a fibre. -/
theorem wld_ae {ρ : ℝ} {G : HField → Curve} {E : Set HField} {α : ℝ} {b : Steps} (hK : narrow K) (hb : b.valid) (hρ : 0 < ρ) (hf : Flat (dual K) b ρ)
    (hα : α ∈ Ioo (-(π / 2)) (π / 2)) (hG : Eqv (dual K) (sideWord .right (wt (dual K) - dl (dual K) α) (dl (dual K) α - 2)) G E) {P : Measure HField}
    {f : HField → HField} (hL : HasLawOn P f b.law) : ∀ᵐ g ∂P, Wld K α ρ G E b (f g) := by
  have hW : ∀ᵐ h ∂b.law, Wld K α ρ G E b h := loc_world (N56_9Fin.flowing_dual hK.1) hb hρ hf hα hG
  rw [← hL.2] at hW
  exact ae_of_ae_map hL.1 hW

/-- The data of the first copy are flat at the source. -/
theorem flat_low (hK : narrow K) (hw : w.branching K) {g : HField} (h : N62_5Fin.Known (N69_2Fin.low K w u g)) :
    ∃ ρ > 0, Flat (dual K) (dat K (N69_2Fin.low K w u g) 0) ρ :=
  flat_dat hK.1 h.slit (N47_2Fin.outerSteps_valid K w) rfl (by show Side.right.θ + π - π = _; simp [Side.θ, Side.sign]; ring) (low_window hK hw g)

/-- **The statement for one program.** -/
theorem seed_one (h69 : Strong69_2) (h66 : N56_9Fin.Used66_3) (hBk : N69_3Fin.BankStep) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u)
    (hq : Able q) (hθ : q.first ∈ strictAngles) (hav : q.avoids D (pt 0)) :
    ∀ᵐ g ∂w.field K, g ∈ Reg K w u → toO (N69_2Fin.low K w u g) 0 (pt 0) = pt (N69_2Fin.low K w u g).z →
      ((way D K u (N69_2Fin.low K w u g) 0 q).map (toD u (N69_2Fin.low K w u g) 0)).initialAgreement (origin q K w u g) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hα : q.first - π ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hvo : (sideWord .right (wt (dual K) - dl (dual K) (q.first - π)) (dl (dual K) (q.first - π) - 2)).ordered :=
    (side_legal (s := .right) (wt_dl hk hα.1) (by linarith [dl_pos hk hα.2])).1
  obtain ⟨G, E, hG⟩ := exists_eqv hk.1 hvo fun c => side_dil _ _ c
  obtain ⟨Gc, hPl⟩ := pln_ae h66 hK hw hu hθ hG
  have hall := fct_ae h69 h66 hBk hK hw hu hD hq hPl
  obtain ⟨h1, h2, κ, hR⟩ := low_rdmL (w := w) hK hu 0
  have hz : ∀ g, cpyN (N69_2Fin.low K w u g) 0 = 0 := fun g => Nat.zero_min _
  simp only [hz] at hR
  have key := N36_2Fin.of_cond hR.given (ev_null hK hw hu D hq) (C := fun g => toO (N69_2Fin.low K w u g) 0 (pt 0) = pt (N69_2Fin.low K w u g).z) (by
    have hfib := ae_of_ae_map hR.given.1 (N43_1Fin.given_all hR.given ((ae_restrict_iff'₀ h1).2 hall))
    filter_upwards [hR.law, hR.same, N62_5Fin.const_ae hR.given, h2, hfib] with g a1 a2 a3 a4 a5 htip
    obtain ⟨ρ, hρ, hf⟩ := flat_low hK hw a4
    filter_upwards [wld_ae hK (dat_valid K (N69_2Fin.low K w u g) 0) hρ hf hα hG a1, a2, a3, a5] with g' b1 b2 b3 b4
    obtain ⟨l, Ψ, c⟩ := b4
    have hs : SameRecord.sameSetting (N69_2Fin.low K w u g') (N69_2Fin.low K w u g) := ⟨rfl, rfl, rfl, b3⟩
    exact fct_det hK hu hG c ((congrFun (toO_same hs 0) _).trans htip) hq hθ hav hρ (b2.symm ▸ hf) (b2.symm ▸ b1))
  exact (ae_restrict_iff'₀ h1).1 key

/-- **`SeedStep`**, for every alphabet. -/
theorem seedStep {A : Set ℝ} (h69 : Strong69_2) (h66 : N56_9Fin.Used66_3) (hBk : N69_3Fin.BankStep) (hA : Alphabet A) : N69_3Fin.SeedStep A := by
  intro D K w u hK hw hu hD
  have hc : (PoolA A).Countable := (N69_3Fin.progs_countable hA.count).mono subset_union_left
  have h1 := (ae_ball_iff hc).2 fun q hq => show ∀ᵐ g ∂w.field K, q.avoids D (pt 0) → g ∈ Reg K w u →
      toO (N69_2Fin.low K w u g) 0 (pt 0) = pt (N69_2Fin.low K w u g).z →
        ((way D K u (N69_2Fin.low K w u g) 0 q).map (toD u (N69_2Fin.low K w u g) 0)).initialAgreement (origin q K w u g) by
    by_cases hav : q.avoids D (pt 0)
    · exact (seed_one h69 h66 hBk hK hw hu hD (N69_3Fin.progs_able hA (Or.inl hq)) (hA.strict (N69_3Fin.first_mem hq)) hav).mono fun g h _ => h
    · exact ae_of_all _ fun g h => absurd h hav
  filter_upwards [h1] with g h l hS htip q hq hav
  exact h q hq hav hS.hit htip

end IGBlueprint.Lib.N69_4Fin
