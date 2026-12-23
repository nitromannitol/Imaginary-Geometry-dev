import IGBlueprint.Lib.N50_2FinGbc
import IGBlueprint.Lib.N47_4FinTcl
import IGBlueprint.Lib.N47_2FinLawFit

/-!
# Node 50.2, `LaterStep` and `InnerStep`: lifts of secants

`pair_int`: two lifts of the secants of one map differ by one multiple of the period, also if zero is left out. `dg_rel`: the diagonal of a
sum of lifts. `fits_of_strip`: each strip chart of a disk of a band fits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H)
open IGBlueprint.Lib.N47_4Fin (dg)

theorem I_mem : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp

theorem two_I_mem : 2 * Complex.I ∈ H := by show (0 : ℝ) < (2 * Complex.I).im; simp

theorem I_ne : Complex.I ≠ 2 * Complex.I := fun h => by have := congrArg Complex.im h; norm_num at this

/-- **Two lifts of the secants differ by one multiple of the period.** -/
theorem pair_int {S : Set ℂ} (h1 : H ⊆ S) (h2 : S ⊆ closure H) {g : ℂ → ℂ} {L M : ℂ → ℂ → ℝ} (hL : PairLift S g L) (hM : PairLift S g M) :
    ∃ n : ℤ, ∀ z ∈ S, ∀ w ∈ S, z ≠ w → L z w = M z w + n * (2 * π) := by
  have hLH := N27_3Fin.pairLift_mono hL h1
  have hMH := N27_3Fin.pairLift_mono hM h1
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (hL.2 _ (h1 I_mem) _ (h1 two_I_mem) I_ne).1 (hM.2 _ (h1 I_mem) _ (h1 two_I_mem) I_ne).1
  refine ⟨n, ?_⟩
  set A : Set (ℂ × ℂ) := {p | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2} with hA
  set B : Set (ℂ × ℂ) := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} with hB
  have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hAB : A ⊆ B := fun p hp => ⟨h1 hp.1, h1 hp.2.1, hp.2.2⟩
  have hBA : B ⊆ closure A := by
    intro p hp
    have h3 : p ∈ closure (H ×ˢ H) := by rw [closure_prod_eq]; exact ⟨h2 hp.1, h2 hp.2.1⟩
    rw [_root_.mem_closure_iff] at h3 ⊢
    intro o hoo hpo
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := h3 _ (hoo.inter hopen) ⟨hpo, hp.2.2⟩
    exact ⟨q, hq1, hq3.1, hq3.2, hq2⟩
  have h4 : EqOn (fun p : ℂ × ℂ => L p.1 p.2 - M p.1 p.2) (fun _ => n * (2 * π)) B :=
    EqOn.of_subset_closure (fun p hp => (N47_2FinLaw.pair_const_H hLH hMH hp.1 hp.2.1 hp.2.2 I_mem two_I_mem I_ne).trans hn)
      (hL.1.sub hM.1) continuousOn_const hAB hBA
  intro z hz w hw hzw
  have := h4 (show (z, w) ∈ B from ⟨hz, hw, hzw⟩)
  have h5 : L z w - M z w = n * (2 * π) := this
  linarith

/-- The value on the diagonal is a limit. -/
theorem dg_tendsto {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (hd : DifferentiableOn ℂ g H) (hi : InjOn g H) (hL : PairLift H g L) {z : ℂ} (hz : z ∈ H) :
    Tendsto (L z) (𝓝[≠] z) (𝓝 (dg L z)) := (turn_arg hd hi hL).2 z hz

theorem dg_lift {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (hd : DifferentiableOn ℂ g H) (hi : InjOn g H) (hL : PairLift H g L) : Lift H g (dg L) :=
  (turn_arg hd hi hL).1

/-- The diagonal in a coordinate. -/
theorem dg_comp {f g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hm : MapsTo f H H) (hd : DifferentiableOn ℂ g H)
    (hi : InjOn g H) (hL : PairLift H g L) {z : ℂ} (hz : z ∈ H) : Tendsto (fun w => L (f z) (f w)) (𝓝[≠] z) (𝓝 (dg L (f z))) := by
  refine (dg_tendsto hd hi hL (hm hz)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((hf.differentiableAt (isOpen_H.mem_nhds hz)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_H.mem_nhds hz)] with w hw hwH e
    exact hw (hfi hwH hz e)

theorem near_ev {z : ℂ} (hz : z ∈ H) : ∀ᶠ w in 𝓝[≠] z, w ∈ H ∧ z ≠ w := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_H.mem_nhds hz)] with w hw hwH using ⟨hwH, fun e => hw e.symm⟩

theorem ne_bot (z : ℂ) : (𝓝[≠] z).NeBot := inferInstance

/-- Two limits at the diagonal. -/
theorem dg_rel {U V : ℂ → ℂ → ℝ} {u v c : ℝ} {z : ℂ} (hz : z ∈ H) (hU : Tendsto (U z) (𝓝[≠] z) (𝓝 u)) (hV : Tendsto (V z) (𝓝[≠] z) (𝓝 v))
    (e : ∀ w ∈ H, z ≠ w → U z w = V z w + c) : u = v + c :=
  tendsto_nhds_unique hU ((hV.add_const c).congr' (by filter_upwards [near_ev hz] with w hw using (e w hw.1 hw.2).symm))

/-- **Each strip chart of a disk of a band fits.** -/
theorem fits_of_strip {Z : BankPair} {T : Chamber} {f : SphereMap} (hT : T ∈ Z.disks) (hp : pole ∉ T.U) (hf : StripChart f T.U T.leave T.enter) :
    Z.fits T f := by
  obtain ⟨g, hg, hgb⟩ := hT.2.2.2
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique hp hf hg
  obtain ⟨b, hb, he'⟩ := N17_2Chart.stripChart_unique hp hg hf
  refine ⟨hf, fun s => ?_⟩
  rw [← hgb s]
  exact Subset.antisymm (bank_dil ha he s) (bank_dil hb he' s)

end IGBlueprint.Lib.N50_2Fin
