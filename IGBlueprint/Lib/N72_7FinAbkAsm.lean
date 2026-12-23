import IGBlueprint.Lib.N72_7FinAbkMov
import IGBlueprint.Lib.N72_7FinAbnDefs
import IGBlueprint.Lib.N50_2FinEjn
import IGBlueprint.Lib.N9_4FinCnjF

/-!
# Node 72.7, `AbsBankN`: the assembly

`AbkCfg` (cone only: no word, no field, no chord): near the collision there is the picture `PicD` of the path. `absBankN_of`: with `top` this gives `AbsBankN`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri)

namespace Abk

/-- The small half disc in the coordinate of `Near`. -/
def nb : Set Sph := pt '' Metric.ball 0 (1 / 8) ∩ closure half

/-- **The picture at the collision.** A late time `v`, a half disc about a point `y` just beyond the collision point, a time `s` for the path from `v`, and an arc `A` in the
coordinate of `Near`, which is the left bank on both sides of the start of the lap; the path up to `s` and `A` are as in `PicD`. -/
structure Cfg (p : ConeProfile) (x : DiskPair) (P : Sph) (t : ℝ) (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap) (s : ℝ≥0) (l r : ℝ) (A : Curve) (O : Set Sph) : Prop where
  lt : (v : ℝ≥0) < T p x.1
  small : ρ < 1
  near : Near p x v y ρ f
  beyond : Beyond p x v y ρ
  tip : x.1.W v < y
  lands : Lands p x v y ρ f P
  alive : Alive x v y ρ s
  before : l ∈ Ioo (0 : ℝ) t
  after : r ∈ Ioo t 1
  simple : A.Simple
  half : A.trace ⊆ closure half
  bank : A.map f = (banks p x .left).part l r
  pic : PicD (x.1.W v) y ((x.1.rest v).arc s) (dk y ρ '' nb) (A.map (dk y ρ)) O

end Abk

/-- **The open part of `AbsBankN`**, a statement about the cone path only. -/
def AbkCfg : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∀ v₀ < T p x.1, ∃ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap) (s : ℝ≥0) (l r : ℝ) (A : Curve) (O : Set Sph), v₀ < v ∧ Abk.Cfg p x d.lap.start t v y ρ f s l r A O

namespace Abk

/-- **The walk ends with the arc.** -/
theorem tail_eq {ρ τ : ℝ} {R L A : Curve} {σ c c₀ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hc : Cl ρ τ) (hR : R.trace ⊆ closure half) (hA : A.trace ⊆ closure half)
    (hσ : σ ∈ Ioc (0 : ℝ) 1) (hcI : c ∈ Ioc (0 : ℝ) 1) (hc₀ : c₀ ∈ Ico (0 : ℝ) c) (h : (R.part 0 σ).map (kh ρ τ) = L.part 0 c) (hB : L.part c₀ c = A.map (kh ρ τ)) :
    ∃ q ∈ Ico (0 : ℝ) σ, R.part q σ = A := by
  have hσI : σ ∈ unitInterval := ⟨hσ.1.le, hσ.2⟩
  have hcI' : c ∈ unitInterval := ⟨hcI.1.le, hcI.2⟩
  have h01 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hs : (R.part 0 σ).trace ⊆ closure half := by
    rw [N15_1.trace_part R le_rfl hσ.1.le hσ.2]
    exact (image_mono (Icc_subset_Icc le_rfl hσ.2)).trans hR
  obtain ⟨θ, hθ⟩ := N47_2Fin.exists_seen ((kh_cont h0 h1 hc).mono hs) ((kh_inj h0 h1 hc).mono hs)
  rw [h] at hθ
  have ha : c₀ / c ∈ unitInterval := ⟨div_nonneg hc₀.1 hcI.1.le, (div_le_one hcI.1).2 hc₀.2.le⟩
  obtain ⟨u, hu, e⟩ := hθ.surj ha
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun e' => by
    rw [e', hθ.one] at e
    have := (div_lt_one hcI.1).2 hc₀.2
    linarith
  have h2 := hθ.part hu h01 hu.2
  rw [e, hθ.one, N50_2Fin.TailE.part_part L hcI' ha h01, N50_2Fin.TailE.part_part R hσI hu h01, mul_one, mul_one, mul_div_cancel₀ _ hcI.1.ne', hB] at h2
  have hq : σ * u ∈ Ico 0 σ := ⟨mul_nonneg hσ.1.le hu.1, mul_lt_of_lt_one_right hσ.1 hu1⟩
  refine ⟨σ * u, hq, (N9_4Fin.map_inj' (kh_cont h0 h1 hc) (kh_inj h0 h1 hc) hA ?_ h2).symm⟩
  rw [N15_1.trace_part R hq.1 hq.2.le hσ.2]
  exact (image_mono (Icc_subset_Icc hq.1 hσ.2)).trans hR

end Abk

open Abk in
/-- **`AbsBankN` from the picture at the collision.** -/
theorem absBankN_of (h : AbkCfg) : AbsBankN := by
  intro p hp hc S hS
  filter_upwards [h p hp hc S hS] with x hx hf hsh d hd t ht e v₀ hv₀
  obtain ⟨v, y, ρ, f, s, l, r, A, O, hv, C⟩ := hx hf hsh d hd t ht e v₀ hv₀
  refine ⟨v, y, ρ, f, s, hv, C.lt, C.small, C.near, C.beyond, C.lands, C.alive, fun w τ g _ hCl hSt L R' hT => ⟨l, C.before, r, C.after, ?_⟩⟩
  have h0 : (0 : ℝ) < ρ := C.near.pos
  have h1 : (ρ : ℝ) < 1 := by exact_mod_cast C.small
  have hcl : Cl ρ τ := hCl.1
  obtain ⟨hpole, σ, hσ, hS'⟩ := hSt
  set Y := crd p.K w g with hY
  have hYc : Y.trace ⊆ closure half := by
    obtain ⟨a, ha, e'⟩ := hT.nice
    rw [← e']; exact N4_1.trace_path_subset ha.1
  have hYs : (Y.part 0 σ).trace ⊆ closure half := by
    rw [N15_1.trace_part Y le_rfl hσ.1 hσ.2]
    exact (image_mono (Icc_subset_Icc le_rfl hσ.2)).trans hYc
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hP : (x.1.rest v).arc s = ((Y.part 0 σ).map exchange).map (circ y τ) := by
    rw [hS', N17_2Chart.map_map cl_cpt cl_cpt hYs hex N3_2.mapsTo_exchange (circ_cont y τ)]
  have hPc : ((Y.part 0 σ).map exchange).trace ⊆ closure half := by
    rw [(N47_2Fin.exists_seen (c := Y.part 0 σ) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn).choose_spec.trace]
    rintro _ ⟨z, hz, rfl⟩
    exact N3_2.mapsTo_exchange (hYs hz)
  have hks := N47_2Fin.exists_seen ((kh_cont h0 h1 hcl).mono C.half) ((kh_inj h0 h1 hcl).mono C.half)
  have hBc : (A.map (kh ρ τ)).trace ⊆ closure half := by
    rw [hks.choose_spec.trace]
    rintro _ ⟨z, hz, rfl⟩
    exact (circ_kh y h0 h1 hcl (C.half hz)).1
  have hBs : (A.map (kh ρ τ)).Simple := hks.choose_spec.simple.2 C.simple
  have hMc : kh ρ τ '' nb ⊆ closure half := by
    rintro _ ⟨z, hz, rfl⟩
    exact (circ_kh y h0 h1 hcl hz.2).1
  have hM : circ y τ '' (kh ρ τ '' nb) = dk y ρ '' nb := by
    rw [← image_comp]
    exact image_congr fun z hz => (circ_kh y h0 h1 hcl hz.2).2
  have hB : (A.map (kh ρ τ)).map (circ y τ) = A.map (dk y ρ) := by
    rw [N17_2Chart.map_map cl_cpt cl_cpt C.half (kh_cont h0 h1 hcl) (fun z hz => (circ_kh y h0 h1 hcl hz).1) (circ_cont y τ)]
    exact N1_2.ofFun_congr fun u hu => (circ_kh y h0 h1 hcl (C.half ⟨u, hu, rfl⟩)).2
  have hpic := C.pic
  rw [hP, ← hM, ← hB] at hpic
  have hPic := pic_of hpole C.tip (by have := C.beyond.2; linarith) hPc hBc hMc hpic
  obtain ⟨c, hc', c₀, hc₀, k1, k2⟩ := top hT hBs hσ hPic
  refine ⟨c, hc', k1, fun R _ hR σ' hσ' _ hRe => ?_⟩
  obtain ⟨q, hq, hqe⟩ := tail_eq h0 h1 hcl hR.2.2 C.half hσ' hc' hc₀ hRe k2
  exact ⟨q, hq, by rw [hqe, C.bank]⟩

end IGBlueprint.Lib.N72_7Fin
