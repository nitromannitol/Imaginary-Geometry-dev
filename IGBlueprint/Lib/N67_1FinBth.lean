import IGBlueprint.Lib.N67_1FinUnq
import IGBlueprint.Lib.N67_1FinNum
import IGBlueprint.Lib.N50_2FinEst
import IGBlueprint.Lib.N65_4FinDefs

/-!
# Node 67.1: common arcs of paths, and the exchange of the rays

`Both x y s t`: the paths `x` at `s` and `y` at `t` have a common incoming and a common outgoing arc. `ray_both`: if the curve of a path is the exchange of the curve
of another path, then the paths are exchanged near each time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co Fol neg LocArc)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N50_2Fin.TailE (Rd)
open IGBlueprint.Lib.N43_3Fin (whl whl_mid whl_zero whl_one)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N33_1Fin (exchange_pt)

variable {x y v : ℝ → ℂ} {s t r : ℝ}

/-- A common incoming and a common outgoing arc. -/
structure Both (x y : ℝ → ℂ) (s t : ℝ) : Prop where
  out : Co x y s t
  inc : Co (neg x) (neg y) (-s) (-t)

theorem Both.symm (h : Both x y s t) : Both y x t s := ⟨h.out.symm, h.inc.symm⟩
theorem Both.trans (h : Both x y s t) (h' : Both y v t r) : Both x v s r := ⟨h.out.trans h'.out, h.inc.trans h'.inc⟩
theorem both_germ (h : Germ x y s t) : Both x y s t := ⟨h.co, h.co_neg⟩

/-- A change of clock. -/
theorem both_of {S : Set ℝ} {σ : ℝ → ℝ} (hS : S ∈ 𝓝 s) (hc : ContinuousOn σ S) (hm : StrictMonoOn σ S) (h : ∀ q ∈ S, y (σ q) = x q) : Both x y s (σ s) := by
  obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hS
  rw [Real.closedBall_eq_Icc] at h1
  exact both_germ ⟨ε, hε, σ, rfl, hc.mono h1, hm.mono h1, fun q hq => h q (h1 hq)⟩

theorem both_eq {S : Set ℝ} (hS : S ∈ 𝓝 s) (h : ∀ q ∈ S, y q = x q) : Both x y s s :=
  both_of (σ := id) hS continuousOn_id (strictMono_id.strictMonoOn _) h

/-- Composition with a function of the plane. -/
theorem co_comp (Ψ : ℂ → ℂ) (h : Co x y s t) : Co (fun q => Ψ (x q)) (fun q => Ψ (y q)) s t := by
  obtain ⟨u, hu, σ, h0, h1, h2, h3⟩ := h
  exact ⟨u, hu, σ, h0, h1, h2, fun q hq => congrArg Ψ (h3 q hq)⟩

theorem Both.comp (Ψ : ℂ → ℂ) (h : Both x y s t) : Both (fun q => Ψ (x q)) (fun q => Ψ (y q)) s t :=
  ⟨co_comp Ψ h.out, co_comp Ψ h.inc⟩

theorem Co.pos (h : Co x y s t) : y t = x s := by
  obtain ⟨u, hu, σ, rfl, h1, h2, h3⟩ := h
  exact h3 s ⟨le_rfl, le_of_lt hu⟩

/-- Contacts can be read on the images. -/
theorem co_move {x' y' : ℝ → ℂ} {s' t' : ℝ} (hx : Both x x' s s') (hy : Both y y' t t') (h : Co x y s t) : Co x' y' s' t' :=
  (hx.out.symm.trans h).trans hy.out

theorem co_move_neg {x' y' : ℝ → ℂ} {s' t' : ℝ} (hx : Both x x' s s') (hy : Both y y' t t') (h : Co (neg x) (neg y) (-s) (-t)) :
    Co (neg x') (neg y') (-s') (-t') :=
  (hx.inc.symm.trans h).trans hy.inc

/-! ### The rays -/

/-- The path is constant on no interval. -/
def Moves (x : ℝ → ℂ) (I : Set ℝ) : Prop := ∀ a b : ℝ, a < b → Icc a b ⊆ I → ∃ c ∈ Icc a b, x c ≠ x a

variable {a a' : ℂ} {I I' : Set ℝ} {c c' : Curve} {q q' : Sph} {φ E κ φ' E' κ' : ℝ → ℝ}

theorem whl_moves (h : Rd a x I c q φ E κ) (hm : Moves x I) (F : Sph → Sph) (hF : Function.Injective F) :
    ∀ u w : ℝ, 0 ≤ u → u < w → w ≤ 1 → ∃ p ∈ Icc u w, F (whl a x q φ p) ≠ F (whl a x q φ u) := by
  intro u w hu huw hw
  by_contra hn
  push Not at hn
  -- a smaller interval inside
  set m := (2 * u + w) / 3 with hmdef
  set n := (u + 2 * w) / 3 with hndef
  have h1 : u < m := by rw [hmdef]; linarith
  have h2 : m < n := by rw [hmdef, hndef]; linarith
  have h3 : n < w := by rw [hndef]; linarith
  have hin : Icc m n ⊆ Ioo (0 : ℝ) 1 := fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hφ : φ m < φ n := h.clk.mono (hin ⟨le_rfl, h2.le⟩) (hin ⟨h2.le, le_rfl⟩) h2
  have himg : φ '' Icc m n ⊇ Icc (φ m) (φ n) := intermediate_value_Icc h2.le (h.clk.cont.mono hin)
  obtain ⟨d, hd, h4⟩ := hm (φ m) (φ n) hφ fun d hd => by
    obtain ⟨p, hp, rfl⟩ := himg hd
    exact h.clk.maps (hin hp)
  obtain ⟨p, hp, rfl⟩ := himg hd
  refine h4 (OnePoint.coe_injective ?_)
  have e1 := hF (hn p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  have e2 := hF (hn m ⟨h1.le, by linarith⟩)
  rw [whl_mid (hin hp)] at e1
  rw [whl_mid (hin ⟨le_rfl, h2.le⟩)] at e2
  exact e1.trans e2.symm

/-- **Exchanged curves of paths.** -/
theorem ray_both (h : Rd a x I c q φ E κ) (h' : Rd a' y I' c' q' φ' E' κ') (hm : Moves x I) (hm' : Moves y I') (hx : ∀ r ∈ I', y r ≠ 0)
    (e : c = c'.map exchange) {t' : ℝ} (ht : t' ∈ I') : ∃ t ∈ I, Both (fun r => -(y r)⁻¹) x t' t := by
  have hcont : ContinuousOn (fun u => exchange (whl a' y q' φ' u)) (Icc 0 1) := (ex_cont.comp h'.cont).continuousOn
  have e1 : c = Curve.ofFun fun u => exchange (whl a' y q' φ' u) := by
    rw [e, h'.eq]; exact N62_7Fin.map_ofFun h'.cont.continuousOn hcont
  obtain ⟨κ₂, h2⟩ := exists_clocked hcont
  have s1 : StrictMonoOn κ (Icc 0 1) := h.clo.strict (whl_moves h hm id Function.injective_id)
  have s2 : StrictMonoOn κ₂ (Icc 0 1) := h2.strict (whl_moves h' hm' exchange ex_inj)
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hu', hφ'⟩ := h'.clk.back t' ht
  set u' := E' t'
  have hu1 := Ioo_subset_Icc_self hu'
  obtain ⟨u, hu, hp⟩ := h.clo.surj (h2.maps hu1)
  have hu0 : u ∈ Ioo (0 : ℝ) 1 := by
    have g1 := s2 I0 hu1 hu'.1
    have g2 := s2 hu1 I1 hu'.2
    rw [h2.zero, ← hp, ← h.clo.zero] at g1
    rw [h2.one, ← hp, ← h.clo.one] at g2
    exact ⟨(s1.lt_iff_lt I0 hu).1 g1, (s1.lt_iff_lt hu I1).1 g2⟩
  have hO : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
  refine ⟨φ u, h.clk.maps hu0, ?_⟩
  have b1 : Both (fun r => -(y (φ' r))⁻¹) (fun r => -(y r)⁻¹) u' t' := by
    rw [← hφ']; exact both_of (Ioo_mem_nhds hu'.1 hu'.2) h'.clk.cont h'.clk.mono fun _ _ => rfl
  have b2 : Both (fun r => -(y (φ' r))⁻¹) (fun r => value (c.run r)) u' (κ₂ u') := by
    refine both_of (Ioo_mem_nhds hu'.1 hu'.2) (h2.cont.mono hO) (s2.mono hO) fun p hp => ?_
    show value (c.run (κ₂ p)) = _
    rw [e1, h2.run p (hO hp), whl_mid hp, exchange_pt (hx _ (h'.clk.maps hp))]; rfl
  have b3 : Both (fun r => x (φ r)) x u (φ u) := both_of (Ioo_mem_nhds hu0.1 hu0.2) h.clk.cont h.clk.mono fun _ _ => rfl
  have b4 : Both (fun r => x (φ r)) (fun r => value (c.run r)) u (κ u) := by
    refine both_of (Ioo_mem_nhds hu0.1 hu0.2) (h.clo.cont.mono hO) (s1.mono hO) fun p hp => ?_
    show value (c.run (κ p)) = _
    rw [h.eq, h.clo.run p (hO hp), whl_mid hp]; rfl
  rw [hp] at b4
  exact (b1.symm.trans b2).trans (b4.symm.trans b3)

end IGBlueprint.Lib.N67_1Fin
