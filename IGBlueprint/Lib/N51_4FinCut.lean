import IGBlueprint.Lib.N51_4FinDefs
import IGBlueprint.Lib.N51_4FinLaw
import IGBlueprint.Lib.N51_1FinTreLim
import IGBlueprint.Lib.N51_1FinLst

/-!
# Node 51.4: the cut after the fusion (the step `CutStep`)

`cc_eq`: the cut `cc` is the cut at the stop `hit`. `given_field`: `given_cut` for the sample. `recovers_past`: the record of the cut determines the code
of the fusion and the one-mark past, so the law given the record is the law given these.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin (Ctx Rcd pr Tame code_eq)
open IGBlueprint.Lib.N21_1Pair (decodeRadial)
open IGBlueprint.Lib.N24_2Fin (cod stp decode_cod)
open IGBlueprint.Lib.N49_1Fin (Cu hF nf cq RT RT_hF field_hF)
open IGBlueprint.Lib.N36_2Fin.Rad (ds cw tc)

/-! ### Laws given less -/

section Coarse
variable {Ω X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] {P : Measure Ω}

/-- A law which does not depend on the past is the law given less. -/
theorem given_coarse {Z : Ω → X} {G : Ω → Y} {ν : Measure Y} [IsProbabilityMeasure ν] (h : Given P Z G fun _ => ν) {F : Ω → X'} (hF : Recovers P Z F) :
    Given P F G fun _ => ν := by
  obtain ⟨h1, f, hf, he⟩ := hF
  have hFm : AEMeasurable F P := (hf.comp_aemeasurable h1).congr he
  refine ⟨hFm, h.2.1, aemeasurable_const, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  have e1 := h.2.2.2.2 (f ⁻¹' A) B (hf hA) hB
  rw [setLIntegral_const] at e1 ⊢
  have e2 : ({ω | F ω ∈ A ∧ G ω ∈ B} : Set Ω) =ᵐ[P] {ω | Z ω ∈ f ⁻¹' A ∧ G ω ∈ B} := he.mono fun ω hω => propext (by
    show F ω ∈ A ∧ _ ↔ f (Z ω) ∈ A ∧ _; rw [hω])
  have e3 : (F ⁻¹' A : Set Ω) =ᵐ[P] Z ⁻¹' (f ⁻¹' A) := he.mono fun ω hω => propext (by show F ω ∈ A ↔ f (Z ω) ∈ A; rw [hω])
  rw [measure_congr e2, measure_congr e3]; exact e1

theorem recovers_trans {Z : Ω → X} {F : Ω → X'} {G : Ω → Y} (h : Recovers P Z F) (h' : Recovers P F G) : Recovers P Z G := by
  obtain ⟨h1, f, hf, he⟩ := h
  obtain ⟨-, g, hg, he'⟩ := h'
  exact ⟨h1, g ∘ f, hg.comp hf, by filter_upwards [he, he'] with ω a b; show g (f (Z ω)) = _; rw [a, b]⟩

theorem recovers_prod {Z : Ω → X} {F : Ω → X'} {G : Ω → Y} (h : Recovers P Z F) (h' : Recovers P Z G) : Recovers P Z fun ω => (F ω, G ω) := by
  obtain ⟨h1, f, hf, he⟩ := h
  obtain ⟨-, g, hg, he'⟩ := h'
  exact ⟨h1, fun z => (f z, g z), hf.prodMk hg, by filter_upwards [he, he'] with ω a b; rw [a, b]⟩

end Coarse

/-! ### The cut -/

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The index of the cut is an index of the word. -/
theorem exists_mark {a : CircleWord} {ρ : ℝ} (h : Nonempty a.Idx) : ∃ k : a.Idx, k.val = sInf {i : ℕ | ∃ j : a.Idx, j.val = i ∧ a.ρ j = ρ} := by
  rcases ({i : ℕ | ∃ j : a.Idx, j.val = i ∧ a.ρ j = ρ}).eq_empty_or_nonempty with h1 | h1
  · rw [h1, Nat.sInf_empty]
    obtain ⟨j⟩ := h
    exact ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩, rfl⟩
  · obtain ⟨j, hj, -⟩ := Nat.sInf_mem h1
    exact ⟨j, hj⟩

theorem cc_eq {k : (w.circular K u).Idx} (hk : k.val = sInf {i : ℕ | ∃ j : (w.circular K u).Idx, j.val = i ∧ (w.circular K u).ρ j = K - 6})
    (g : HField) : cc K w u g = ⟨u, radialTarget K w u g, k.val, hit (w.circular K u) k (radialTarget K w u g)⟩ := by
  have e : hit (w.circular K u) k (radialTarget K w u g) = sInf {t : ℝ≥0 | (radialTarget K w u g).firstFull (w.circular K u) < t ∧
      (radialTarget K w u g).V k.val t - (radialTarget K w u g).W t = π} := by
    unfold hit
    congr 1; ext t
    have : (radialTarget K w u g).gap (w.circular K u) k t = (radialTarget K w u g).V k.val t - (radialTarget K w u g).W t := by
      show _ + (w.circular K u).offset k - _ = _
      rw [N51_1Fin.circ_off, add_zero]
    show _ ∧ _ = π ↔ _ ∧ _ = π
    rw [this]
  rw [e, hk]; rfl

/-- What is used of the sample. -/
structure Smp (K : ℝ) (w : Word) (u : ℂ) (k : (w.circular K u).Idx) (ζ : HField → Rcd) (g : HField) : Prop where
  tame : Tame (radialTarget K w u g)
  aft : Aft (w.circular K u) k (radialTarget K w u g)
  code : ζ g = (hit (w.circular K u) k (radialTarget K w u g), cod (hit (w.circular K u) k (radialTarget K w u g)) (radialTarget K w u g))

section Rec
variable {k : (w.circular K u).Idx} {ζ : HField → Rcd} {g g' : HField}

/-- The record determines the past of the fusion. -/
theorem past_det (h : Smp K w u k ζ g) (h' : Smp K w u k ζ g') (e : ζ g = ζ g') : Fusion.past (fusedAt K w g u) = Fusion.past (fusedAt K w g' u) := by
  have e1 := e
  rw [h.code, h'.code] at e1
  obtain ⟨e2, e3⟩ := code_eq h.tame h'.tame e1
  set r := radialTarget K w u g
  set r' := radialTarget K w u g'
  have hW : ∀ s ≤ hit (w.circular K u) k r, r.W s = r'.W s := fun s hs => by
    rw [← N24_2Fin.stp_W hs r, e3, N24_2Fin.stp_W hs]
  have hV : ∀ s ≤ hit (w.circular K u) k r, ∀ i, r.V i s = r'.V i s := fun s hs i => by
    rw [← N24_2Fin.stp_V hs r, e3, N24_2Fin.stp_V hs]
  have hg : ∀ s ≤ hit (w.circular K u) k r, (r.allFused (w.circular K u) s ↔ r'.allFused (w.circular K u) s) := fun s hs => by
    have : ∀ i, r.gap (w.circular K u) i s = r'.gap (w.circular K u) i s := fun i => by
      show r.V i s + _ - r.W s = r'.V i s + _ - r'.W s
      rw [hW s hs, hV s hs]
    unfold Radial.allFused Radial.fullFusion
    simp only [this]
  have hT : r.firstFull (w.circular K u) = r'.firstFull (w.circular K u) := by
    refine le_antisymm ?_ ?_
    · exact csInf_le (OrderBot.bddBelow _) ((hg _ (by rw [e2]; exact h'.aft.hit_mem.1.le)).2 h'.aft.full)
    · exact csInf_le (OrderBot.bddBelow _) ((hg _ h.aft.hit_mem.1.le).1 h.aft.full)
  show (r.arc (r.firstFull (w.circular K u))).map _ = (r'.arc (r'.firstFull (w.circular K u))).map _
  rw [← hT]
  congr 1
  refine N1_2.ofFun_congr fun v hv => ?_
  have hs : ((r.firstFull (w.circular K u) : ℝ) * v).toNNReal ≤ hit (w.circular K u) k r := by
    refine le_trans ?_ h.aft.hit_mem.1.le
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right (r.firstFull (w.circular K u)).coe_nonneg hv.2
  show pt (r.tip _) = pt (r'.tip _)
  rw [← N51_1Fin.tip_stp hs r, e3, N51_1Fin.tip_stp hs]

/-- **The record determines the past of the cut.** -/
theorem recovers_past (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H)
    (hk : k.val = sInf {i : ℕ | ∃ j : (w.circular K u).Idx, j.val = i ∧ (w.circular K u).ρ j = K - 6})
    (hζ : AEMeasurable ζ (w.field K)) (h : ∀ᵐ g ∂w.field K, Smp K w u k ζ g) : Recovers (w.field K) ζ (cp K w u) := by
  have hP : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K w
  have h1 := N51_1Fin.codeStep h35 K w hK hw u hu
  have h2 : Recovers (w.field K) ζ fun g => Fusion.past (fusedAt K w g u) :=
    N32_3Fin.recovers_std N51_1Fin.stdAe_word hζ h1.1 (D := {g | Smp K w u k ζ g}) h fun g hg g' hg' e => past_det hg hg' e
  refine recovers_prod (recovers_trans h2 h1) ⟨hζ, fun z s => ((decodeRadial z.2).W s, (decodeRadial z.2).V k.val s), ?_, ?_⟩
  · have hd : Measurable fun z : Rcd => decodeRadial z.2 := N21_1Pair.measurable_decodeRadial.comp measurable_snd
    exact Measurable.of_eval fun s => ((N35_2Fin.measurable_W s).comp hd).prodMk ((N35_2Fin.measurable_V _ s).comp hd)
  · filter_upwards [h] with g hg
    rw [cc_eq hk, hg.code]
    show (fun s => ((decodeRadial (cod _ _)).W s, (decodeRadial (cod _ _)).V k.val s)) = _
    rw [decode_cod hg.tame.cset hg.tame.life]; rfl

end Rec

theorem const_cq (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : w.diskConstant K u = cq K := by
  have hK0 : 0 < K := by linarith [hK.1]
  rw [N51_1Fin.const_val hK0 hw.1.1 hu, ← N49_2Fin.rk_eq hK .left N51_1Fin.I_mem, N49_2Fin.rk_const hK .left N51_1Fin.I_mem]
  unfold N49_2Fin.rK; ring

/-- **The step `CutStep`.** -/
theorem cutStep : CutStep := by
  intro h35 K w hK hw u hu
  have hK0 : 0 < K := by linarith [hK.1]
  have hJ : IsProbabilityMeasure (Word.bare.field K) := N15_8Fin.isProb_field K .bare
  obtain ⟨ε, M, h⟩ := N51_1Fin.ctx hK hw hu
  obtain ⟨hm, hl⟩ := N51_1Fin.pr_law h35 hK hw hu
  rw [const_cq hK hw hu] at h hl
  have hP := h.data.prob
  set a := w.circular K u with ha
  have hne : Nonempty a.Idx := by
    obtain ⟨x, hx⟩ := h.pair.exists
    obtain ⟨i, -⟩ := hx.2.1.marks
    exact ⟨i⟩
  obtain ⟨k, hk⟩ := exists_mark (a := a) (ρ := K - 6) hne
  obtain ⟨Z, hZ, hZe, hG, hT⟩ := given_cut h35 hK h k
  have hpa := h.pair
  have hA := after_ae hK h k
  rw [← hl] at hZe hG hT hpa hA
  have hS : ∀ᵐ g ∂w.field K, Smp K w u k (Z ∘ pr K w u) g := by
    filter_upwards [ae_of_ae_map hm hZe, ae_of_ae_map hm hpa, ae_of_ae_map hm hA] with g h1 h2 h3
    exact ⟨h2.1, h3, h1⟩
  have hG' := N73_1Fin.given_pull hm hG
  -- the cut of the sample
  have hc : ∀ᵐ g ∂w.field K, Fusion.time (fusedAt K w g u) < (cc K w u g).t ∧ (cc K w u g).gap = π ∧ (cc K w u g).v = vI ∧
      cf K w u g = gZ K a (Z (pr K w u g), rst2 K a k (pr K w u g)) ∧ (cc K w u g).V = wZ a (Z (pr K w u g)) + π := by
    filter_upwards [hS] with g hg
    have hp := Real.pi_pos
    have e1 := hg.aft.hit_mem
    have e2 : (cc K w u g).gap = π := by
      rw [cc_eq hk]
      have h3 := e1.2
      have h4 : (radialTarget K w u g).V k.val _ + a.offset k - (radialTarget K w u g).W _ = π := h3
      rw [h.off, add_zero] at h4; exact h4
    have e3 : (cc K w u g).v = vI := by
      unfold OneCut.v fullTurn vI; rw [e2]; congr 1; ring
    have e4 : (cc K w u g).V = wZ a (Z (pr K w u g)) + π := by
      have h5 : wZ a (Z (pr K w u g)) = (cc K w u g).W := by
        have h6 : Z (pr K w u g) = _ := hg.code
        rw [h6, cc_eq hk]
        show ((decodeRadial (cod _ _)).atCut a _).w = _
        exact congrArg CircleWord.w (N24_2Fin.wd_cod hg.tame.cset hg.tame.life a _)
      rw [h5, ← e2]; unfold OneCut.gap; ring
    have hcu : Cu (cc K w u g) := by
      refine ⟨by show _ ∈ _; rw [e2]; unfold fullTurn; constructor <;> linarith, hu, ?_, ?_⟩
      · rw [cc_eq hk]; exact hg.tame.cset.1
      · rw [cc_eq hk]; exact hg.tame.gen _
    refine ⟨?_, e2, e3, ?_, e4⟩
    · rw [cc_eq hk]; exact e1.1
    · show (cc K w u g).field K g = _
      rw [field_hF hcu K g, e3, e4, cc_eq hk]; rfl
  constructor
  · have h1 : Given (w.field K) (Z ∘ pr K w u) (cf K w u) fun _ => Word.bare.field K :=
      RMk.given_congr hG' EventuallyEq.rfl (hc.mono fun g hg => hg.2.2.2.1.symm)
    exact given_coarse h1 (recovers_past h35 hK hw hu hk h1.1 hS)
  · filter_upwards [hc, ae_of_ae_map hm hT, hS] with g ⟨h1, h2, h3, h4, h5⟩ ⟨q1, q2, q3⟩ h6
    refine ⟨h1, h2, ?_⟩
    have e : radialTarget K .bare (cc K w u g).v (cf K w u g) = uZ K a (Z (pr K w u g), rst2 K a k (pr K w u g)) := by
      rw [h3, h4]
      show RT K vI (hF K vI _) = _
      rw [RT_hF vI_spec.1, vI_spec.2]; rfl
    intro t
    have h7 := N49_1Fin.ext_qs q1.1 q2.1 q3 t
    show (radialTarget K .bare (cc K w u g).v (cf K w u g)).W t = _
    rw [e, h7, h5, cc_eq hk]; rfl

end IGBlueprint.Lib.N51_4Fin
