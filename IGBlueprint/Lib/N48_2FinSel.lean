import IGBlueprint.Lib.N48_2FinSce
import IGBlueprint.Lib.N48_3FinKrc

/-!
# Node 48.2: measurable selection

`sel_lim`: a limit along measurable choices. `rnd_val`: a random continuous function at a random point. `rnd_inv`: the inverse of a random chart at a
random point. `edge_meas`, `Fc_meas`, `Ac_meas`: the data of the exterior of a random piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real NNReal Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_4Fin (Gf Lf Kf ext_eq mapOut canon hull argDeriv_eq measurableSet_ext measurable_Gf measurable_edge)
open IGBlueprint.Lib.N29_8Fin (Gf_Fi)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **A limit along measurable choices.** -/
theorem sel_lim {E : Type} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ℕ → Set Ω} {v : ℕ → Ω → E} {L : Ω → E} (hS : ∀ j n, NullMeasurableSet (S j n) μ) (hv : ∀ n, AEMeasurable (v n) μ)
    (hex : ∀ᵐ ω ∂μ, ∀ j, ∃ n, ω ∈ S j n)
    (hl : ∀ᵐ ω ∂μ, ∀ N : ℕ → ℕ, (∀ j, ω ∈ S j (N j)) → Tendsto (fun j => v (N j) ω) atTop (𝓝 (L ω))) : AEMeasurable L μ := by
  choose S' h1 h2 h3 using fun j n => (hS j n).exists_measurable_superset_ae_eq
  have hex' : ∀ (j : ℕ) (ω : Ω), ∃ n, ω ∈ S' j n ∨ ∀ m, ω ∉ S' j m := fun j ω => by
    by_cases h : ∃ n, ω ∈ S' j n
    · exact h.imp fun n hn => .inl hn
    · push Not at h; exact ⟨0, .inr h⟩
  let N : ℕ → Ω → ℕ := fun j ω => Nat.find (hex' j ω)
  have hm : ∀ j, Measurable fun ω => (hv (N j ω)).mk (v (N j ω)) ω := fun j =>
    Measurable.find (f := fun n ω => (hv n).mk (v n) ω) (p := fun n ω => ω ∈ S' j n ∨ ∀ m, ω ∉ S' j m) (fun n => (hv n).measurable_mk)
      (fun n => (h2 j n).union (MeasurableSet.congr (MeasurableSet.iInter fun m => (h2 j m).compl)
        (by ext ω; simp only [mem_iInter, mem_compl_iff]; rfl))) (hex' j)
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (hm j).aemeasurable) ?_
  have h4 : ∀ᵐ ω ∂μ, ∀ j n, ω ∈ S' j n ↔ ω ∈ S j n := ae_all_iff.2 fun j => ae_all_iff.2 fun n => (h3 j n).mono fun ω h => iff_of_eq h
  filter_upwards [hex, hl, h4, ae_all_iff.2 fun n => (hv n).ae_eq_mk] with ω a b c d
  have h5 : ∀ j, ω ∈ S j (N j ω) := fun j => by
    refine (c j _).1 ((Nat.find_spec (hex' j ω)).resolve_right fun h => ?_)
    obtain ⟨n, hn⟩ := a j
    exact h n ((c j n).2 hn)
  exact (b _ h5).congr fun j => d _

/-- A dense sequence of the half-plane. -/
theorem exists_dH : ∃ z : ℕ → ℂ, (∀ n, z n ∈ H) ∧ ∀ O : Set ℂ, IsOpen O → (O ∩ H).Nonempty → ∃ n, z n ∈ O := by
  have : Nonempty H := ⟨⟨_, I_H⟩⟩
  refine ⟨fun n => (TopologicalSpace.denseSeq H n : H), fun n => (TopologicalSpace.denseSeq H n).2, fun O hO ⟨x, hx, hxH⟩ => ?_⟩
  exact (TopologicalSpace.denseRange_denseSeq H).exists_mem_open (hO.preimage continuous_subtype_val) ⟨⟨x, hxH⟩, hx⟩

theorem small_tendsto {y : ℂ} {u : ℕ → ℂ} (h : ∀ j : ℕ, ‖u j - y‖ < 1 / ((j : ℝ) + 1)) : Tendsto u atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (h j).le) tendsto_one_div_add_atTop_nhds_zero_nat

theorem pos_j (j : ℕ) : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity

section
variable {U : Ω → Set ℂ} (hU : ∀ᵐ ω ∂μ, IsOpen (U ω) ∧ U ω ⊆ H) (hUm : ∀ z ∈ H, NullMeasurableSet {ω | z ∈ U ω} μ)
include hU hUm

/-- **A random continuous function on a random domain at a random point.** -/
theorem rnd_val' {E : Type} [Zero E] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {F : Ω → ℂ → E} {p : Ω → ℂ} (hF : ∀ z ∈ H, AEMeasurable (fun ω => if z ∈ U ω then F ω z else 0) μ) (hp : AEMeasurable p μ)
    (hpH : ∀ᵐ ω ∂μ, p ω ∈ U ω) (hc : ∀ᵐ ω ∂μ, ContinuousOn (F ω) (U ω)) : AEMeasurable (fun ω => F ω (p ω)) μ := by
  obtain ⟨z, hz, hd⟩ := exists_dH
  refine sel_lim (S := fun j n => {ω | z n ∈ U ω} ∩ {ω | ‖z n - p ω‖ < 1 / ((j : ℝ) + 1)}) (v := fun n ω => if z n ∈ U ω then F ω (z n) else 0)
    (fun j n => ?_) (fun n => hF _ (hz n)) ?_ ?_
  · exact (hUm _ (hz n)).inter (nullMeasurableSet_lt (aemeasurable_const.sub hp).norm aemeasurable_const)
  · filter_upwards [hpH, hU] with ω h h1 j
    obtain ⟨n, hn⟩ := hd (U ω ∩ Metric.ball (p ω) (1 / ((j : ℝ) + 1))) (h1.1.inter Metric.isOpen_ball)
      ⟨_, ⟨h, Metric.mem_ball_self (pos_j j)⟩, h1.2 h⟩
    exact ⟨n, hn.1, mem_ball_iff_norm.1 hn.2⟩
  · filter_upwards [hpH, hc, hU] with ω h1 h2 h3 N hN
    refine ((((h2 _ h1).continuousAt (h3.1.mem_nhds h1)).tendsto).comp (small_tendsto fun j => (hN j).2)).congr fun j => ?_
    exact (ite_eq_left (hN j).1).symm

/-- **The inverse of a random chart on a random domain at a random point.** -/
theorem rnd_inv' {F : Ω → ℂ → ℂ} {V : Ω → Set ℂ} {y : Ω → ℂ} (hF : ∀ z ∈ H, AEMeasurable (fun ω => if z ∈ U ω then F ω z else 0) μ)
    (hy : AEMeasurable y μ) (hyV : ∀ᵐ ω ∂μ, y ω ∈ V ω) (hc : ∀ᵐ ω ∂μ, IsConformalBijection (F ω) (U ω) (V ω)) :
    AEMeasurable (fun ω => invFunOn (F ω) (U ω) (y ω)) μ := by
  obtain ⟨z, hz, hd⟩ := exists_dH
  refine sel_lim (S := fun j n => {ω | z n ∈ U ω} ∩ {ω | ‖(if z n ∈ U ω then F ω (z n) else 0) - y ω‖ < 1 / ((j : ℝ) + 1)})
    (v := fun n _ => z n) (fun j n => ?_) (fun n => aemeasurable_const) ?_ ?_
  · exact (hUm _ (hz n)).inter (nullMeasurableSet_lt ((hF _ (hz n)).sub hy).norm aemeasurable_const)
  · filter_upwards [hyV, hc, hU] with ω h1 h2 h0 j
    obtain ⟨x, hx, hxy⟩ := h2.2.surjOn h1
    have h3 : IsOpen (U ω ∩ F ω ⁻¹' Metric.ball (y ω) (1 / ((j : ℝ) + 1))) :=
      h2.1.continuousOn.isOpen_inter_preimage h0.1 Metric.isOpen_ball
    have h4 : F ω x ∈ Metric.ball (y ω) (1 / ((j : ℝ) + 1)) := by rw [hxy]; exact Metric.mem_ball_self (pos_j j)
    obtain ⟨n, hn⟩ := hd _ h3 ⟨x, ⟨hx, h4⟩, h0.2 hx⟩
    refine ⟨n, hn.1, ?_⟩
    show ‖(if z n ∈ U ω then F ω (z n) else 0) - y ω‖ < _
    rw [ite_eq_left hn.1]; exact mem_ball_iff_norm.1 hn.2
  · filter_upwards [hyV, hc, hU] with ω h1 h2 h0 N hN
    have hinv := InteractingSLE.isConformalBijection_invFunOn h0.1 h2
    have hVo : IsOpen (V ω) := by
      rw [← h2.2.image_eq]; exact SmallGammaGeodesics.CC.isOpen_image_conf h0.1 h2.1 h2.2.injOn
    have h3 := (((hinv.1.continuousOn _ h1).continuousAt (hVo.mem_nhds h1)).tendsto).comp (small_tendsto (u := fun j => F ω (z (N j))) fun j => by
      have h4 : ‖(if z (N j) ∈ U ω then F ω (z (N j)) else 0) - y ω‖ < 1 / ((j : ℝ) + 1) := (hN j).2
      have h5 : z (N j) ∈ U ω := (hN j).1
      rwa [ite_eq_left h5] at h4)
    refine h3.congr fun j => ?_
    exact h2.2.injOn.leftInvOn_invFunOn (hN j).1

end

theorem all_H {z : ℂ} (hz : z ∈ H) : NullMeasurableSet {_ω : Ω | z ∈ H} μ := by
  have : {_ω : Ω | z ∈ H} = univ := by ext; simp [hz]
  rw [this]; exact .univ

/-- **A random continuous function at a random point.** -/
theorem rnd_val {E : Type} [Zero E] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {F : Ω → ℂ → E} {p : Ω → ℂ} (hF : ∀ z ∈ H, AEMeasurable (fun ω => F ω z) μ) (hp : AEMeasurable p μ) (hpH : ∀ᵐ ω ∂μ, p ω ∈ H)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (F ω) H) : AEMeasurable (fun ω => F ω (p ω)) μ :=
  rnd_val' (U := fun _ => H) (ae_of_all _ fun _ => ⟨QuantumZipper.isOpen_H, subset_rfl⟩) (fun _ hz => all_H hz)
    (fun z hz => (hF z hz).congr (ae_of_all _ fun _ => (ite_eq_left hz).symm)) hp hpH hc

/-- **The inverse of a random chart at a random point.** -/
theorem rnd_inv {F : Ω → ℂ → ℂ} {V : Ω → Set ℂ} {y : Ω → ℂ} (hF : ∀ z ∈ H, AEMeasurable (fun ω => F ω z) μ) (hy : AEMeasurable y μ)
    (hyV : ∀ᵐ ω ∂μ, y ω ∈ V ω) (hc : ∀ᵐ ω ∂μ, IsConformalBijection (F ω) H (V ω)) : AEMeasurable (fun ω => invFunOn (F ω) H (y ω)) μ :=
  rnd_inv' (U := fun _ => H) (ae_of_all _ fun _ => ⟨QuantumZipper.isOpen_H, subset_rfl⟩) (fun _ hz => all_H hz)
    (fun z hz => (hF z hz).congr (ae_of_all _ fun _ => (ite_eq_left hz).symm)) hy hyV hc

/-! ### The data of the exterior of a random piece -/

section
variable {A : Ω → Curve} (hA : AEMeasurable A μ) (hc : ∀ᵐ ω ∂μ, Cut (A ω))
include hA hc

theorem exists_good : ∃ (B : Ω → Curve) (G : Set Ω), Measurable B ∧ MeasurableSet G ∧ (∀ ω ∈ G, Cut (B ω)) ∧ ∀ᵐ ω ∂μ, ω ∈ G ∧ A ω = B ω := by
  have h1 : ∀ᵐ ω ∂μ, Cut (hA.mk A ω) := by filter_upwards [hc, hA.ae_eq_mk] with ω a b; rwa [← b]
  refine ⟨hA.mk A, (toMeasurable μ {ω | Cut (hA.mk A ω)}ᶜ)ᶜ, hA.measurable_mk, (measurableSet_toMeasurable _ _).compl, fun ω h => ?_, ?_⟩
  · by_contra hn; exact h (subset_toMeasurable _ _ hn)
  · filter_upwards [hA.ae_eq_mk, measure_eq_zero_iff_ae_notMem.1 ((measure_toMeasurable _).trans (mem_ae_iff.1 h1))] with ω a b using ⟨b, a⟩

theorem ext_null (z : ℂ) : NullMeasurableSet {ω | z ∈ Ex (A ω)} μ := by
  obtain ⟨B, G, hB, hG, hcG, hae⟩ := exists_good hA hc
  refine ((measurableSet_ext hG (X := fun ω => N48_3Fin.tl (B ω)) (t := 1) (fun ω h => (hcG ω h).valid)
    (fun s _ => (N48_3Fin.meas_tl s).comp hB) z).nullMeasurableSet).congr ?_
  filter_upwards [hae] with ω h
  refine propext ?_
  show (ω ∈ G ∧ z ∈ H \ Kf (vp (B ω)) 1) ↔ z ∈ Ex (A ω)
  rw [h.2, (hcG ω h.1).ex]; exact and_iff_right h.1

theorem edge_meas (s : Side) : AEMeasurable (fun ω => (A ω).endImage s) μ := by
  obtain ⟨B, G, hB, hG, hcG, hae⟩ := exists_good hA hc
  refine ((measurable_edge hG (X := fun ω => N48_3Fin.tl (B ω)) (t := 1) (fun ω h => (hcG ω h).valid)
    (fun s _ => (N48_3Fin.meas_tl s).comp hB) s).aemeasurable).congr ?_
  filter_upwards [hae] with ω h
  exact (ite_eq_left h.1).trans ((vp_edge (B ω) s).trans (by rw [h.2]))

omit hA in
theorem ext_dom : ∀ᵐ ω ∂μ, IsOpen (Ex (A ω)) ∧ Ex (A ω) ⊆ H := by
  filter_upwards [hc] with ω h
  rw [h.ex]; exact ⟨(hull h.valid 1).isOpen, sdiff_subset⟩

/-- **The exterior chart is measurable.** -/
theorem Fc_meas {y : Ω → ℂ} (hy : AEMeasurable y μ) (hyH : ∀ᵐ ω ∂μ, y ω ∈ H) : AEMeasurable (fun ω => Fc (A ω) (y ω)) μ := by
  obtain ⟨B, G, hB, hG, hcG, hae⟩ := exists_good hA hc
  have hinv : ∀ {C : Curve}, Cut C → IsConformalBijection (Gf (vp C) 1) (Ex C) H := fun h => by rw [h.ex]; exact (mapOut h.valid 1).1
  refine (rnd_inv' (U := fun ω => Ex (A ω)) (F := fun ω => Gf (vp (A ω)) 1) (V := fun _ => H) (ext_dom hc) (fun z _ => ext_null hA hc z)
    (fun z _ => ?_) hy hyH (hc.mono fun ω h => hinv h)).congr ?_
  · refine ((measurable_Gf hG (X := fun ω => N48_3Fin.tl (B ω)) (t := 1) (fun ω h => (hcG ω h).valid)
      (fun s _ => (N48_3Fin.meas_tl s).comp hB) z).aemeasurable).congr ?_
    filter_upwards [hae] with ω h
    show (if ω ∈ G ∧ z ∈ H \ Kf (vp (B ω)) 1 then Gf (vp (B ω)) 1 z else 0) = if z ∈ Ex (A ω) then Gf (vp (A ω)) 1 z else 0
    rw [h.2, (hcG ω h.1).ex]; simp only [h.1, true_and]; congr
  · filter_upwards [hc, hyH] with ω h h2
    have h3 := h.conf.2.mapsTo h2
    have h4 : Gf (vp (A ω)) 1 (Fc (A ω) (y ω)) = y ω := by rw [Fc_eq]; exact Gf_Fi h.valid h2
    show invFunOn (Gf (vp (A ω)) 1) (Ex (A ω)) (y ω) = Fc (A ω) (y ω)
    conv_lhs => rw [← h4]
    exact (hinv h).2.injOn.leftInvOn_invFunOn h3

/-- **The argument of the exterior chart is measurable.** -/
theorem Ac_meas {y : Ω → ℂ} (hy : AEMeasurable y μ) (hyH : ∀ᵐ ω ∂μ, y ω ∈ H) : AEMeasurable (fun ω => Ac (A ω) (y ω)) μ := by
  obtain ⟨B, G, hB, hG, hcG, hae⟩ := exists_good hA hc
  refine AEMeasurable.neg (f := fun ω => (A ω).halfCut.argDeriv 1 (Fc (A ω) (y ω))) ?_
  refine rnd_val' (U := fun ω => Ex (A ω)) (F := fun ω => (A ω).halfCut.argDeriv 1) (ext_dom hc) (fun z _ => ext_null hA hc z)
    (fun z _ => ?_) (Fc_meas hA hc hy hyH) ?_ ?_
  · have hEm := measurableSet_ext hG (X := fun ω => N48_3Fin.tl (B ω)) (t := 1) (fun ω h => (hcG ω h).valid)
      (fun s _ => (N48_3Fin.meas_tl s).comp hB) z
    refine ((N48_3Fin.chart_meas hG (X := fun ω => N48_3Fin.tl (B ω)) (t := 1) (fun ω h => (hcG ω h).valid)
      (fun s _ => (N48_3Fin.meas_tl s).comp hB) hEm (fun ω h => h.1) (z := z) fun ω h => ?_).2.aemeasurable).congr ?_
    · exact (ext_eq (hcG ω h.1).valid 1).symm ▸ h.2
    · filter_upwards [hae] with ω h
      show (if ω ∈ G ∧ z ∈ H \ Kf (vp (B ω)) 1 then (vp (B ω)).argDeriv 1 z else 0) = if z ∈ Ex (A ω) then (A ω).halfCut.argDeriv 1 z else 0
      rw [h.2, (hcG ω h.1).ex, vp_arg]; simp only [h.1, true_and]; congr
  · filter_upwards [hc, hyH] with ω h h2 using h.conf.2.mapsTo h2
  · filter_upwards [hc] with ω h
    have h1 : ContinuousOn (fun z => (Lf (vp (A ω)) 1 z).im) (Ex (A ω)) := by
      rw [h.ex]; exact Complex.continuous_im.comp_continuousOn (canon h.valid 1).1.1.continuousOn
    refine h1.congr fun z hz => ?_
    rw [← vp_arg]; exact argDeriv_eq h.valid 1 (by rw [vp_ext]; exact hz)

end

end IGBlueprint.Lib.N48_2Fin
