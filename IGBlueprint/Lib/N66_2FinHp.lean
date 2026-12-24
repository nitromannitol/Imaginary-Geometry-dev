import IGBlueprint.Lib.N66_2FinFwd
import IGBlueprint.Lib.N66_2FinTip

/-!
# Node 66.2: a half path in the clock of its capacity

`a` is a half path whose capacity is an increasing bijection, `W` its driver, `ρ` the inverse of the capacity. `inner_flow`: along a solution
of the chordal equation of `W ∘ ρ` the points `f_{ρ r}(X r)` of the half-plane are the same. `edge_flow`: a real solution which ends inside
the edge started inside the edge.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin InteractingSLE
open InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow InteractingSLE.Certify2426
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
local notation "QH" => QuantumZipper.H

/-! ### The clock -/

/-- The time at which the capacity is `t`. -/
def rho (a : HalfPath) (t : ℝ≥0) : ℝ≥0 := Function.invFun a.cap t

section
variable {a : HalfPath} (hi : StrictMono a.cap) (hs : Function.Surjective a.cap)

include hs in
theorem cap_rho (t : ℝ≥0) : a.cap (rho a t) = t := Function.invFun_eq (hs t)

include hi in
theorem rho_cap (t : ℝ≥0) : rho a (a.cap t) = t := Function.leftInverse_invFun hi.injective t

include hi hs in
theorem rho_strict : StrictMono (rho a) := fun s t h => by
  rw [← hi.lt_iff_lt, cap_rho hs, cap_rho hs]; exact h

include hi hs in
theorem rho_cont : Continuous (rho a) :=
  (rho_strict hi hs).monotone.continuous_of_surjective fun t => ⟨a.cap t, rho_cap hi t⟩

include hi in
theorem rho_zero (ha : a.valid) : rho a 0 = 0 := by
  have := rho_cap hi 0
  rwa [cap_zero ha] at this

end

/-! ### Solutions -/

section
variable {W : ℝ≥0 → ℝ} {s t : ℝ≥0}

theorem sol_congr {u v : ℝ → ℝ} {z : ℂ} {T : ℝ} {x : ℝ → ℂ} (h : ∀ r ∈ Icc (0 : ℝ) T, u r = v r) (hx : IsForwardSol u z T x) :
    IsForwardSol v z T x := ⟨hx.1, fun r hr => ⟨(hx.2 r hr).1, by rw [← h r hr]; exact (hx.2 r hr).2⟩⟩

/-- Two solutions one after the other. -/
theorem Flow.glue (hst : s ≤ t) {X Y : ℝ → ℂ} (hX : Flow W 0 s X) (hY : Flow W s t Y) (h : X s = Y s) :
    Flow W 0 t fun r => if r ≤ s then X r else Y r := by
  intro r hr
  have h0 : ((0 : ℝ≥0) : ℝ) ≤ s := NNReal.coe_le_coe.2 zero_le
  have h1 : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hv : ∀ hrs : r ≤ s, X r = if r ≤ s then X r else Y r := fun hrs => (ite_eq_left hrs).symm
  have hv' : ∀ hrs : (s : ℝ) ≤ r, Y r = if r ≤ s then X r else Y r := fun hrs => by
    split_ifs with h2
    · rw [le_antisymm h2 hrs]; exact h.symm
    · rfl
  refine ⟨?_, hasDerivWithinAt_glue hr h0 h1 (fun hrs => ?_) (fun hrs => ?_) h⟩
  · rcases le_total r s with hrs | hrs
    · simp only [← hv hrs]; exact (hX r ⟨hr.1, hrs⟩).1
    · simp only [← hv' hrs]; exact (hY r ⟨hrs, hr.2⟩).1
  · simp only [← hv hrs]; exact (hX r ⟨hr.1, hrs⟩).2
  · simp only [← hv' hrs]; exact (hY r ⟨hrs, hr.2⟩).2

/-- The gap of a positive solution of `u` as a solution of the chordal equation, if `u` is the driver on `[0,t]`. -/
theorem flow_of_pos {u : ℝ → ℝ} (h0 : W 0 = 0) (hu : ∀ r ∈ Icc (0 : ℝ) t, u r = W r.toNNReal) {y : ℝ} {X : ℝ → ℝ} (hX : IsPosSol u y t X) :
    Flow W 0 t fun r => ((X r + u r : ℝ) : ℂ) := by
  have h1 := isForwardSol_ofReal_of_isPosSol hX
  have h2 := sol_congr (v := sh W 0) (fun r hr => by rw [sh_at hr.1, h0, NNReal.coe_zero, zero_add, sub_zero, hu r hr]) h1
  have h3 := (flow_of_sol (W := W) (s := 0) (h := t) (ζ := y) (by rw [h0]; simpa using h2)).1
  rw [zero_add] at h3
  intro r hr
  obtain ⟨e1, e2⟩ := h3 r hr
  simp only [NNReal.coe_zero, sub_zero] at e1 e2
  have hr' : r ∈ Icc (0 : ℝ) t := hr
  refine ⟨by push_cast; rw [hu r hr']; exact e1, ?_⟩
  refine (e2.congr_of_mem (fun q hq => ?_) hr).congr_deriv ?_
  · push_cast; rw [hu q hq]
  · push_cast; rw [hu r hr']

/-- A real solution of the chordal equation above the driver keeps its first point alive. -/
theorem pos_of_flow {u : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0) (hu : ∀ r ∈ Icc (0 : ℝ) t, u r = W r.toNNReal) {X : ℝ → ℝ}
    (hX : Flow W 0 t fun r => (X r : ℂ)) (hp : ∀ r ∈ Icc (0 : ℝ) t, u r < X r) : IsPosSol u (X 0) t fun r => X r - u r := by
  have h1 := sol_of_flow (s := 0) (h := t) hW (by rw [zero_add]; exact hX)
  simp only [NNReal.coe_zero, zero_add, h0, Complex.ofReal_zero, sub_zero] at h1
  have h2 := sol_congr (v := u) (fun r hr => by rw [sh_at hr.1, h0, NNReal.coe_zero, zero_add, sub_zero, hu r hr]) h1
  have he : ∀ r ∈ Icc (0 : ℝ) t, (X r : ℂ) - (W r.toNNReal : ℂ) = ((X r - u r : ℝ) : ℂ) := fun r hr => by rw [hu r hr]; push_cast; rfl
  refine ⟨?_, fun r hr => ⟨sub_pos.2 (hp r hr), ?_⟩⟩
  · have := (Complex.continuous_re.comp_continuousOn h2.1)
    refine this.congr fun r hr => ?_
    show _ = ((X r : ℂ) - (W r.toNNReal : ℂ)).re
    rw [he r hr, Complex.ofReal_re]
  · have h3 := (h2.2 r hr).2
    rw [show (fun r => (X r : ℂ) - (W r.toNNReal : ℂ)) r = ((X r - u r : ℝ) : ℂ) from he r hr] at h3
    have h4 : ∫ q in (0 : ℝ)..r, (2 : ℂ) / ((X q : ℂ) - (W q.toNNReal : ℂ)) = ((∫ q in (0 : ℝ)..r, 2 / (X q - u q) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun q hq => ?_
      rw [uIcc_of_le hr.1] at hq
      rw [he q ⟨hq.1, hq.2.trans hr.2⟩]; push_cast; rfl
    rw [h4] at h3
    exact_mod_cast h3

end

/-! ### The path in the clock of its capacity -/

section
variable {a : HalfPath} {W : ℝ≥0 → ℝ} (ha : a.valid) (hi : StrictMono a.cap) (hs : Function.Surjective a.cap) (hW : a.driven W)
include ha hi hs hW

theorem drv_rho {t : ℝ≥0} : ∃ u : ℝ → ℝ, Drv a u W (rho a t) ∧ ∀ r ∈ Icc (0 : ℝ) t, u r = W (rho a r.toNNReal) := by
  have h := driven_drv_of ha hi hW (rho a t)
  refine ⟨_, h, fun r hr => ?_⟩
  have h1 := h.eq (rho a r.toNNReal) ((rho_strict hi hs).monotone (Real.toNNReal_le_iff_le_coe.2 hr.2))
  rwa [cap_rho hs, Real.coe_toNNReal _ hr.1] at h1

theorem loc_cont : Continuous fun t => W (rho a t) := (driven_cont ha hW).comp (rho_cont hi hs)

omit hs in
theorem loc_zero : W (rho a 0) = 0 := by rw [rho_zero hi ha, hW.1]

/-- **The points of the half-plane move with the flow.** -/
theorem inner_flow {s t : ℝ≥0} (hst : s ≤ t) {X : ℝ → ℂ} (hX : Flow (fun r => W (rho a r)) s t X) (ht' : X t ∈ QH) :
    Fi a (rho a s) (X s) = Fi a (rho a t) (X t) := by
  obtain ⟨u, hd, hu⟩ := drv_rho ha hi hs hW (t := t)
  set T := rho a t with hT
  have hcT : a.cap T = t := cap_rho hs t
  set p := Fi a T (X t) with hp
  have hpK : p ∈ QH \ Kf a T := (Fi_conf ha T).2.mapsTo ht'
  have hle : ∀ {r : ℝ≥0}, r ≤ t → rho a r ≤ T := fun h => (rho_strict hi hs).monotone h
  have hpf : p ∉ fwdHull u t := by have := hd.hullE T le_rfl; rw [hcT] at this; rw [← this]; exact hpK.2
  obtain ⟨x, hx⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull (NNReal.coe_nonneg t) hpK.1 hpf
  have h0 : W (rho a 0) = 0 := loc_zero ha hi hW
  have h1 := sol_congr (v := sh (fun r => W (rho a r)) 0) (fun r hr => by
    rw [sh_at hr.1, h0, NNReal.coe_zero, zero_add, sub_zero, hu r hr]) hx
  have h2 := (flow_of_sol (W := fun r => W (rho a r)) (s := 0) (h := t) (ζ := p) (by rw [h0]; simpa using h1)).1
  rw [zero_add] at h2
  -- the solution from `p` is the mapping-out function
  have hY : ∀ r ≤ t, x ((r : ℝ) - (0 : ℝ≥0)) + ((W (rho a (r : ℝ).toNNReal) : ℝ) : ℂ) = Gf a (rho a r) p := fun r hr => by
    have h3 := hd.mapE (rho a r) (hle hr) (show p ∈ QH \ Kf a (rho a r) from ⟨hpK.1, fun h => hpK.2 (Kf_mono (hle hr) h)⟩)
    rw [h3]
    simp only
    rw [cap_rho hs, QuantumZipper.fwdMap_eq hd.c hpK.1 hx ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hr⟩, hu r ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hr⟩]
    simp
  have h4 := hX.eq_end (loc_cont ha hi hs hW) hst (h2.mono zero_le le_rfl) (by
    rw [hY t le_rfl, ← hT, hp, Gf_Fi ha ht'])
  have h5 := h4 ⟨le_rfl, NNReal.coe_le_coe.2 hst⟩
  simp only at h5
  rw [hY s hst] at h5
  rw [h5, Fi_Gf ha ⟨hpK.1, fun h => hpK.2 (Kf_mono (hle hst) h)⟩]

/-- **The edges move at least with the flow.** -/
theorem edge_flow (d : Side) {s t : ℝ≥0} (hst : s ≤ t) {X : ℝ → ℝ} (hX : RFlow (fun r => d.sign * W (rho a r)) s t X)
    (h : X t < d.sign * a.edge d (rho a t)) : X s ≤ d.sign * a.edge d (rho a s) := by
  by_contra hn
  push Not at hn
  obtain ⟨x, hx, hB⟩ := exists_Bv (d := d) (t := rho a s) ha (y := d.sign * X s) (by rwa [sgn_mul])
  obtain ⟨u, hd, hu⟩ := drv_rho ha hi hs hW (t := t)
  have hsT : rho a s ≤ rho a t := (rho_strict hi hs).monotone hst
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hV : Continuous fun r => d.sign * u r := continuous_const.mul hd.c
  have hW' : Continuous fun r => d.sign * W (rho a r) := continuous_const.mul (loc_cont ha hi hs hW)
  have h0 : (fun r => d.sign * W (rho a r)) 0 = 0 := by simp only; rw [loc_zero ha hi hW, mul_zero]
  have hu' : ∀ r ∈ Icc (0 : ℝ) t, d.sign * u r = (fun r => d.sign * W (rho a r)) r.toNNReal := fun r hr => by simp only [hu r hr]
  -- the point `x` lives until the time `s`
  have h1 := hd.alive hsT hx
  have h2 := hd.val_eq hsT hx h1
  rw [cap_rho hs] at h1 h2
  rw [hB, sgn_mul] at h2
  have h3 := h1.isPosSol hV
  have h4 := flow_of_pos (W := fun r => d.sign * W (rho a r)) h0 (fun r hr => hu' r ⟨hr.1, hr.2.trans hst'⟩) h3
  have hXs : ((cflow (fun r => d.sign * u r) (d.sign * x) s + d.sign * u s : ℝ) : ℂ) = (X s : ℂ) := by
    rw [← h2]; unfold gImg; congr 1; ring
  -- and with `X` until the time `t`
  have h5 := h4.glue hst hX.flow hXs
  let Z : ℝ → ℝ := fun r => if r ≤ s then cflow (fun r => d.sign * u r) (d.sign * x) r + d.sign * u r else X r
  have hZ : (fun r : ℝ => if r ≤ s then ((cflow (fun r => d.sign * u r) (d.sign * x) r + d.sign * u r : ℝ) : ℂ) else (X r : ℂ)) = fun r => (Z r : ℂ) := by
    funext r; simp only [Z]; split_ifs <;> rfl
  rw [hZ] at h5
  have h6 := pos_of_flow hW' h0 hu' h5 fun r hr => by
    simp only [Z]
    split_ifs with hrs
    · linarith [(h3.2 r ⟨hr.1, hrs⟩).1]
    · rw [hu' r hr]; exact (hX r ⟨(not_le.1 hrs).le, hr.2⟩).1
  have hZ0 : Z 0 = d.sign * x := by
    simp only [Z]
    rw [ite_eq_left s.coe_nonneg, (h3.2 0 ⟨le_rfl, s.coe_nonneg⟩).2, intervalIntegral.integral_same]; ring
  rw [hZ0] at h6
  have hal : Alive (fun r => d.sign * u r) (d.sign * x) (a.cap (rho a t)) := by rw [cap_rho hs]; exact ⟨_, h6⟩
  have hxt : a.extent d (rho a t) < d.sign * x := by
    by_contra hc
    exact hd.not_alive le_rfl (not_lt.1 hc) hal
  have h7 := hd.val_eq le_rfl hxt hal
  rw [cap_rho hs] at h7 hal
  have h8 : gImg (fun r => d.sign * u r) (d.sign * x) t = X t := by
    have h9 := isPosSol_unique hV (hal.isPosSol hV) h6 t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩
    simp only [Z] at h9
    unfold gImg
    rw [h9]
    split_ifs with hts
    · have : (t : ℝ) = s := le_antisymm hts hst'
      rw [this]
      have := Complex.ofReal_injective hXs
      linarith
    · ring
  obtain ⟨e1, e2⟩ := edge_sInf (s := d) (t := rho a t) ha
  have h10 := csInf_le e1 (mem_image_of_mem _ (show d.sign * x ∈ Ioi (a.extent d (rho a t)) from hxt))
  rw [← e2] at h10
  have h11 : N29_3M.F (Gf a (rho a t)) d.sign (d.sign * x) = d.sign * Bv a (rho a t) x := by
    show d.sign * Bv a (rho a t) (d.sign * (d.sign * x)) = _
    rw [sgn_mul]
  rw [h11, ← h7, h8] at h10
  linarith

end

end IGBlueprint.Lib.N66_2Fin
