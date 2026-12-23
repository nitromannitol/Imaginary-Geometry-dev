import IGBlueprint.Lib.N68_1FinMai
import IGBlueprint.Lib.N68_1FinInn
import IGBlueprint.Lib.N67_2FinSit
import IGBlueprint.Lib.N67_2Fin
import IGBlueprint.Lib.N64_2Fin

/-!
# Node 68.1: the banks of a filling word (`inr_ae`)

`Inr`: what is used of a filling word, one target and one field: the banks have their shape, on each shore there is a last visited point, not at a break,
and the bank runs along the shore from there on; the path misses the pole. `inr_ae`: this holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (liftC lc wp)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N67_2Fin (Core map_clock lap_wp ray_parts sheet_left sheet_right)

local notation "I" => unitInterval

/-- What is used of the cell word `b`, the place `q` and the field `h`. -/
structure Inr (K : ℝ) (b : Word) (q : ℂ) (h : HField) : Prop where
  shape : properShape K b q h (geometricBanks K b q h)
  tl : ∀ s : Side, ∃ v ∈ s.opp.ray, v ∉ b.breaks ∧ (∀ x ∈ s.opp.ray, realPt x ∈ (interiorTarget K b q h).trace → |x| ≤ |v|) ∧
    ∃ τ ∈ I, coverIn q ((geometricBanks K b q h s).run τ) = realPt v ∧
      ∀ r ∈ Icc τ 1, coverIn q ((geometricBanks K b q h s).run r) ∈ closure s.opp.physicalRay
  exit : pole ∉ (interiorTarget K b q h).trace

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField}

/-- **The end of the inner bank.** -/
theorem tl_of {r : Radial} {T : ℝ≥0} {c : Curve} {t₀ : ℝ} (hC : Core u r T c t₀ (geometricBanks K w u g)) (hl : stoppingLaw K w u g) (s : Side) :
    ∃ v ∈ s.opp.ray, v ∉ w.breaks ∧ (∀ x ∈ s.opp.ray, realPt x ∈ coverIn u '' (liftC r).trace → |x| ≤ |v|) ∧
      ∃ τ ∈ I, coverIn u ((geometricBanks K w u g s).run τ) = realPt v ∧
        ∀ r ∈ Icc τ 1, coverIn u ((geometricBanks K w u g s).run r) ∈ closure s.opp.physicalRay := by
  have hs := hl s
  have hu := hC.cho.mem
  set Z := geometricBanks K w u g with hZ
  set F := coverIn u with hF
  set a := matchingAccess K w u g s with ha
  obtain ⟨⟨hM, hsh, τ, hτ, hv, hlap, hpre⟩, hleast, -⟩ := hs
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, -⟩ := hM
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  have hFs : ContinuousOn F (Z s).trace := hC.F_cont.mono ((Core.bank_rim s).trans subset_union_right)
  have hF0 : F (Z s).start = pt u := by rw [show (Z s).start = pt 0 from hC.mem0' s]; exact N56_9Fin.coverIn_zero u
  have hF1 : F (Z s).finish = pt 0 := by rw [show (Z s).finish = pole from hC.mem1' s]; exact N56_9Fin.coverIn_pole hu
  have hu0 : pt u ≠ pt 0 := fun e => by have := hu; rw [OnePoint.coe_injective e] at this; exact lt_irrefl (0 : ℝ) this
  obtain ⟨hL, φ, f1, f2, f3, f4, f5, f6⟩ := map_clock hFs (by rw [hF0, hF1]; exact hu0)
  have hst : stoppedBank K w u g s = (Z s).map F := rfl
  rw [hst] at hpre m3
  have hat : a.time ∈ I := ⟨m2.1.le, m2.2.le⟩
  have hφ : a.time = φ τ := by
    have h1 := f6 0 τ le_rfl hτI.1 hτI.2
    rw [f3] at h1
    have h2 : ((Z s).map F).part 0 a.time = ((Z s).map F).part 0 (φ τ) := hpre.trans h1.symm
    rcases le_total a.time (φ τ) with h3 | h3
    · exact (N56_9Fin.part_mid hat (f2 τ hτI) h3 le_rfl hL h2).symm
    · exact N56_9Fin.part_mid (f2 τ hτI) hat h3 le_rfl hL h2.symm
  set x : ℝ := (value a.vertex).re with hx
  have hvc : (Z s).run τ ∈ closure half := hC.rim_cl (Core.bank_rim s (run_mem _ hτI))
  have hx0 : 0 < s.opp.sign * x := m5
  obtain ⟨α, -, eα⟩ := hC.real_of hvc (x := x) (fun h1 => by rw [h1, mul_zero] at hx0; exact lt_irrefl _ hx0) (hv.symm.trans m4)
  have hα : s.opp.sign * α ∈ Ioo 0 (2 * π) := by
    have h1 := hlap
    rw [show (geometricBanks K w u g s).run τ = wp α from eα, lap_wp, hsh] at h1
    have hpi := Real.pi_pos
    have h2 : α = α / (2 * π) * (2 * π) := by field_simp
    rw [h2]
    cases s
    · rw [sheet_left] at h1
      simp only [Side.opp, Side.sign]
      constructor <;> nlinarith [h1.1, h1.2]
    · rw [sheet_right] at h1
      simp only [Side.opp, Side.sign]
      constructor <;> nlinarith [h1.1, h1.2]
  have hFα : F (wp α) = realPt x := by rw [← eα]; exact hv.symm.trans m4
  obtain ⟨t1, t2, t3⟩ := hC.tail s hτI hα hx0 eα hFα
  refine ⟨x, m5, m6, fun y hy0 hy => ?_, τ, hτI, by rw [eα]; exact hFα, fun r hr => (t1 ⟨_, ⟨r, hr, rfl⟩, rfl⟩).1⟩
  have hy0 : 0 < s.opp.sign * y := hy0
  have habs : ∀ {z : ℝ}, 0 < s.opp.sign * z → |z| = s.opp.sign * z := fun {z} hz => by
    have h1 : |s.opp.sign * z| = |z| := by rw [abs_mul, show |s.opp.sign| = 1 by cases s <;> simp [Side.opp, Side.sign], one_mul]
    rw [← h1, abs_of_pos hz]
  rw [habs hy0, habs hx0]
  by_contra! h1
  obtain ⟨t₁, ht₁, x₁, α₁, b1, b2, b3, b4, b5, b6⟩ := t3 y h1 hy w.breaks
  have ht₁I : t₁ ∈ I := ⟨ht₁.1.le, ht₁.2.le.trans hτI.2⟩
  have hr1 : ((Z s).map F).run (φ t₁) = realPt x₁ := by rw [f5 t₁ ht₁I]; show F _ = _; rw [b5]; exact b6
  have hφ1 : φ t₁ < a.time := by
    rw [hφ]
    refine lt_of_le_of_ne (f1 ht₁I hτI ht₁.2.le) fun h2 => b2 ?_
    rw [h2, ← hφ, m3, m4] at hr1
    exact (Complex.ofReal_injective (OnePoint.coe_injective hr1)).symm
  have hφ0 : 0 < φ t₁ := (f2 t₁ ht₁I).1.lt_of_ne fun h2 => by
    have h3 := f5 0 mem0
    have h4 : realPt x₁ = pt u := by
      rw [← hr1, ← h2]; rw [f3] at h3; exact h3.trans hF0
    exact N7_3Fin.realPt_not_half x₁ (h4 ▸ ⟨u, hu, rfl⟩)
  obtain ⟨p, q, c1, c2, c3, c4, c5, c6, c7⟩ := ray_parts s.opp b3
  have hcand : (⟨φ t₁, s.select 0 (-1), realPt x₁, s.opp, p, q, -(w.cum s.opp |x₁|) * lam K⟩ : StopAccess) ∈
      N56_9Fin.stopCandidates K w u g s (stoppedBank K w u g s) := by
    refine ⟨⟨rfl, ⟨hφ0, hφ1.trans m2.2⟩, hr1, rfl, b3, b1, rfl, c1, c2, c3, c4, c5, c6, c7⟩, rfl, t₁, ⟨ht₁.1, ht₁.2.trans hτ.2⟩, ?_, ?_, ?_⟩
    · show realPt x₁ = F ((Z s).run t₁); rw [b5]; exact b6.symm
    · show lapOf ((Z s).run t₁) ∈ _
      rw [b5, lap_wp]
      have hpi := Real.pi_pos
      cases s
      · rw [sheet_left]; simp only [Side.opp, Side.sign] at b4
        exact ⟨by have := b4.1; apply div_pos <;> linarith, by rw [div_lt_iff₀ (by positivity)]; linarith [b4.2]⟩
      · rw [sheet_right]; simp only [Side.opp, Side.sign] at b4
        exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith [b4.2], by rw [div_lt_iff₀ (by positivity)]; linarith [b4.1]⟩
    · have h2 := f6 0 t₁ le_rfl ht₁I.1 ht₁I.2
      rw [f3] at h2; exact h2
  exact absurd (hleast.2 ⟨_, hcand, rfl⟩) (not_le.2 hφ1)

/-- **The banks of a filling word.** -/
theorem inr_ae (J : Inps) (hK : narrow K) (hw : w.filling K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Inr K w u g := by
  have hb := N49_4Fin.filling_branching hK hw
  have hK0 : 0 < K := by linarith [hK.1]
  filter_upwards [gd_ae J hK (N67_2Fin.filling_stopped hK hw) hu, J.inp.fact_ae hK hb hu, (N64_2Fin.factStep J.h35 K w hK hb u hu).2 hw,
    N47_3Fin.graph_joint hK0 hw.1.1, N49_4Fin.chd_ae hK hw, N67_1Fin.miss_pole J.h35 hK (N49_4Fin.filling_twoEnded hK hw) hu]
    with g g1 ⟨g2, g3, g4⟩ ⟨g5, g6, t, ht, g7⟩ g8 g9 g10
  have hs := g1.shape
  have hp := proj_gen hu g1.shape.1
  rw [← g8] at g7
  have hlift : fullLift K w u g = liftC (Fusion.r (fusedAt K w g u)) := N57_2Fin.trace_eq g3.run.whole g3.run.gen u g3.start
  have hv := g3.marked.1
  obtain ⟨h1, h2, -⟩ := N49_3Fin.halfStep (fusedAt K w g u) hu g3.run
  have hcut : N51_1Fin.Tre.Cut (graphPath K w g) (Fusion.past (fusedAt K w g u)) u :=
    ⟨hu, ⟨t, ⟨ht.1, ht.2.le⟩, g7⟩, h2, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
  unfold N56_9Fin.properShape at hs
  simp only [hlift] at hs
  have hC : Core u (Fusion.r (fusedAt K w g u)) (Fusion.time (fusedAt K w g u)) (graphPath K w g) t (geometricBanks K w u g) :=
    ⟨⟨g3.run.whole, g3.run.gen, g3.start, hu, g3.time, g9, ht, by rw [g7]; exact hcut, g7⟩, by rw [g7]; exact g1.inner, hs.2.2.2.2, hs.1.2.1, hs.2.1⟩
  refine ⟨g1.shape, fun s => ?_, g10.2.2⟩
  obtain ⟨v, v1, v2, v3, v4⟩ := tl_of hC g1.stop s
  refine ⟨v, v1, v2, fun x hx hx' => v3 x hx ?_, v4⟩
  rw [← hlift, ← hp]; exact hx'

end IGBlueprint.Lib.N68_1Fin
