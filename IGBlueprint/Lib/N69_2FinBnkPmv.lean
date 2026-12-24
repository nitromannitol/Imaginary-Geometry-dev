import IGBlueprint.Lib.N69_2FinBnkGre

/-!
# Node 69.2, `BankStep`: the coordinate change of a copy near a port

**`port_mov`**: near the real point `y` of a copy which goes to the port `σ`, the inverse of the coordinate change, seen from the port, is a map `N` as in `Mov`. **`port_seen`**: the outward
field, seen in the chart of the slit from the port and turned, is the turned field of the walk seen through `N`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (real_of real_mem upWin)
open IGBlueprint.Lib.N59_2Fin (hf isOpen_uh)
open IGBlueprint.Lib.N69_3Fin (toO)
open QuantumZipper (Hbar)

variable {a : Arrival} {i : ℕ} {y ρ : ℝ} {σ : Side} {N : ℂ → ℂ} {η : ℂ → ℝ}

theorem port_mov (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) (hf : fin a i y) (hv : imR a i y = a.port σ) :
    ∃ (N : ℂ → ℂ) (η : ℂ → ℝ) (ρ : ℝ), 0 < ρ ∧ Mov N η 0 ρ ∧ (N 0).re = y ∧ (∀ z ∈ ball (0 : ℂ) ρ, localCoord (Rm a i) (N z) = a.port σ + z) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, z ∈ Hbar → toO a i (pt (N z)) = pt (N59_2Fin.hf a.stem (a.port σ + z))) ∧
      ∀ z, η z = fullTurn * turnN a i y - alp a i (N z) := by
  set v₀ := a.port σ with hv₀
  have hok0 := (mi_im hg hf).1
  rw [hv] at hok0
  set T : ℂ → ℂ := fun z => (v₀ : ℂ) + z with hT
  have Tr : ∀ x : ℝ, T x = ((v₀ + x : ℝ) : ℂ) := fun x => by show (v₀ : ℂ) + x = _; push_cast; rfl
  have T0 : T 0 = (v₀ : ℂ) := add_zero _
  have cT : Continuous T := by fun_prop
  have TH : ∀ z ∈ H, T z ∈ H := fun z hz' => by
    show 0 < ((v₀ : ℂ) + z).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hz'
  have M0 : (miV a i (T 0)).re = y := by rw [T0, ← hv]; exact (mi_im hg hf).2
  have cM : ContinuousAt (fun z => miV a i (T z)) 0 := by
    refine ContinuousAt.comp (g := miV a i) ?_ cT.continuousAt
    rw [T0]; exact (mi_diff hok0).continuousAt
  have ev2 : ∀ᶠ z : ℂ in 𝓝 0, i = a.index.natAbs ∨ 0 < (gapV a i - (v₀ - srcV a i)) * (gapV a i - ((T z).re - srcV a i)) := by
    by_cases hi : i = a.index.natAbs
    · exact Eventually.of_forall fun _ => Or.inl hi
    · have : ContinuousAt (fun z => (gapV a i - (v₀ - srcV a i)) * (gapV a i - ((T z).re - srcV a i))) 0 :=
        continuousAt_const.mul (continuousAt_const.sub ((Complex.continuous_re.continuousAt.comp cT.continuousAt).sub continuousAt_const))
      refine (this.eventually (lt_mem_nhds ?_)).mono fun _ h => Or.inr h
      show 0 < (gapV a i - (v₀ - srcV a i)) * (gapV a i - ((T 0).re - srcV a i))
      rw [T0, Complex.ofReal_re]
      exact mul_self_pos.2 ((ok_real.1 hok0).resolve_left hi)
  have ev3 : ∀ᶠ z : ℂ in 𝓝 0, turnN a i (miV a i (T z)).re = turnN a i y := by
    have : ContinuousAt (fun z => (miV a i (T z)).re) 0 := Complex.continuous_re.continuousAt.comp cM
    have h2 : ∀ᶠ y' in 𝓝 (miV a i (T 0)).re, turnN a i y' = turnN a i y := by rw [M0]; exact turn_near hf
    exact Tendsto.eventually (f := fun z => (miV a i (T z)).re) this h2
  obtain ⟨ρ, hρ, hbb⟩ := Metric.eventually_nhds_iff_ball.1 (ev2.and ev3)
  have okR : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) ρ → okV a i (T x) := fun x hx => by
    have h2 := (hbb x hx).1
    rw [Tr x] at h2 ⊢
    rw [ok_real]; rw [Complex.ofReal_re] at h2
    exact h2.imp id fun h h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h
  have okA : ∀ z ∈ ball (0 : ℂ) ρ, okV a i (T z) := fun z hz => by
    by_contra hn
    unfold okV at hn; push Not at hn
    rcases (hbb z hz).1 with h4 | h4
    · exact hn.1 h4
    · have h5 := congrArg Complex.re hn.2
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h5
      rw [h5, mul_zero] at h4; exact lt_irrefl _ h4
  have hdM : ∀ z ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (fun z => miV a i (T z)) z := fun z hz =>
    (mi_diff (okA z hz)).comp z (by fun_prop)
  have hback : ∀ z ∈ ball (0 : ℂ) ρ, localCoord (Rm a i) (miV a i (T z)) = T z := fun z hz => coord_mi hg (okA z hz)
  have e0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  refine ⟨fun z => miV a i (T z), fun z => fullTurn * turnN a i y - alp a i (miV a i (T z)), ρ, hρ, ?_, M0, hback, ?_, fun _ => rfl⟩
  · refine ⟨?_, ?_, fun z hz hz' => mi_up hg (TH z hz'), ?_, ?_, ?_, ?_⟩ <;> rw [e0]
    · exact fun z hz => (hdM z hz).differentiableWithinAt
    · intro z hz w hw e
      have h2 : T z = T w := by rw [← hback z hz, ← hback w hw]; exact congrArg _ e
      exact add_left_cancel h2
    · intro x _
      show (miV a i (T x)).im = 0
      rw [Tr x, mi_real, Complex.ofReal_im]
    · intro v w hv hw hvw
      show (miV a i (T v)).re < (miV a i (T w)).re
      have h2 := (hbb v hv).1
      have h3 := (hbb w hw).1
      rw [Tr v, Complex.ofReal_re] at h2
      rw [Tr w, Complex.ofReal_re] at h3
      rw [Tr v, Tr w]
      refine mi_mono hg (by linarith) ?_
      by_cases hi : i = a.index.natAbs
      · exact Or.inl hi
      · right
        have h5 := mul_pos (h2.resolve_left hi) (h3.resolve_left hi)
        have h6 : 0 < (gapV a i - (v₀ - srcV a i)) ^ 2 := by
          have := (ok_real.1 hok0).resolve_left hi; positivity
        refine pos_of_mul_pos_right (a := (gapV a i - (v₀ - srcV a i)) ^ 2) ?_ h6.le
        calc _ < _ := h5
          _ = _ := by ring
    · have hU : IsOpen (ball (0 : ℂ) ρ ∩ H) := isOpen_ball.inter isOpen_uh
      have hMH : MapsTo (fun z => miV a i (T z)) (ball (0 : ℂ) ρ ∩ H) H := fun z hz => mi_up hg (TH z hz.2)
      have c1 : ContinuousOn (fun z => miV a i (T z)) (ball (0 : ℂ) ρ ∩ H) := fun z hz => (hdM z hz.1).continuousAt.continuousWithinAt
      have hL := alp_lift (a := a) (i := i) hg
      refine ⟨continuousOn_const.sub (hL.1.comp c1 hMH), fun z hz' => ?_⟩
      have h2 : localCoord (Rm a i) ∘ (fun z => miV a i (T z)) =ᶠ[𝓝 z] T := by
        filter_upwards [hU.mem_nhds hz'] with w hw
        exact hback w hw.1
      have h3 := hL.2 _ (hMH hz')
      have h4 := h2.deriv_eq
      have d2 : DifferentiableAt ℂ (localCoord (Rm a i)) (miV a i (T z)) := (mob_conf (Rm_mob hg)).hol.differentiableAt (isOpen_uh.mem_nhds (hMH hz'))
      have dT : deriv T z = 1 := by rw [hT, deriv_const_add]; exact deriv_id z
      rw [deriv_comp z d2 (hdM z hz'.1), dT] at h4
      have h5 : ArgOf (fullTurn * turnN a i y) (1 : ℂ) := by
        have := WindSwap.argOf_add_turn (x := 0) (ζ := (1 : ℂ)) ⟨one_ne_zero, by simp [cis]⟩ (turnN a i y)
        rw [zero_add, mul_comm] at this; exact this
      exact N40_4Fin.argOf_div (by rw [h4]; exact h5) h3
    · intro v hv
      have hin : ∀ᶠ z in 𝓝[H] (v : ℂ), z ∈ ball (0 : ℂ) ρ ∩ H := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hv)] with z h h'; exact ⟨h', h⟩
      obtain ⟨k1, k2⟩ := im_mi hg (Tr v ▸ okR v hv)
      have t2 : Tendsto (fun z => miV a i (T z)) (𝓝[H] (v : ℂ)) (𝓝[H] (((miV a i (T v)).re : ℝ) : ℂ)) := by
        have e : (((miV a i (T v)).re : ℝ) : ℂ) = miV a i (T v) := by rw [Tr v, ← mi_real]
        rw [e]
        refine tendsto_nhdsWithin_iff.2 ⟨(hdM v hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [hin] with z hz; exact mi_up hg (TH z hz.2)
      rw [← Tr v] at k1 k2
      have h5 := (alp_lim hg k1).comp t2
      rw [(hbb v hv).2] at h5
      have h6 := (tendsto_const_nhds (x := fullTurn * (turnN a i y : ℝ))).sub h5
      rw [sub_self] at h6
      exact h6
  · intro z hz' hzb
    show a.stem.hydroChart (Rm a i (pt (miV a i (T z)))) = _
    rw [rm_mi hg (okA z hz'), N59_2Fin.hydroChart_pt hz.hy (show (0:ℝ) ≤ (T z).im by
      show 0 ≤ ((v₀ : ℂ) + z).im
      rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hzb)]

/-- **The field near a port.** -/
theorem port_seen (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) (hM : Mov N η 0 ρ)
    (hR : ∀ z ∈ ball (0 : ℂ) ρ, localCoord (Rm a i) (N z) = a.port σ + z) {c : ℝ} (hη : ∀ z, η z = c - alp a i (N z)) {p q : ℝ} (hpq : p = q - c) :
    Seen a.k N η 0 ρ (coordField hWin (fun v => hf a.stem (a.port σ + v)) (fun v => a.stem.hydroArg (a.port σ + v)) (chi a.k) (shift a.h (p * chi a.k)))
      (shift (ofV a i) (q * chi a.k)) := by
  have e0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  set W := upWin (isOpen_ball (x := ((0 : ℝ) : ℂ)) (ε := ρ)) with hW
  have hle : W ≤ hWin := fun z hz => hz.2
  have hP := (port_tip hz σ).plate
  set fP := fun v : ℂ => hf a.stem (a.port σ + v) with hfP
  set θP := fun v : ℂ => a.stem.hydroArg (a.port σ + v) with hθP
  have c2 := toO_conf (i := i) hz hg
  have e3 : EqOn (localCoord (toO a i)) (hf a.stem ∘ localCoord (Rm a i)) H := fun z hz' => (toO_pt hz hg hz').2
  have hd : DifferentiableOn ℂ (localCoord (toO a i)) H := c2.hol.congr e3
  have hj : InjOn (localCoord (toO a i)) H := c2.inj.congr e3.symm
  have hu : MapsTo (localCoord (toO a i)) H H := fun z hz' => by rw [e3 hz']; exact c2.maps hz'
  have hβ := (slit_arg (i := i) hz hg).1
  have hMW : DifferentiableOn ℂ N (points W) := hM.diff.mono fun z hz => hz.1
  have hMj : InjOn N (points W) := hM.inj.mono fun z hz => hz.1
  have hMu : MapsTo N (points W) (points hWin) := fun z hz => hM.up z hz.1 hz.2
  have hηc : ContinuousOn η (points W) := hM.lift.1
  have hWH : points W ⊆ H := fun z hz => hz.2
  have pd := hP.hol.mono hWH
  have pj := hP.inj.mono hWH
  have pu : MapsTo fP (points W) (points hWin) := fun z hz' => hP.up hz'.2
  have pc : ContinuousOn θP (points W) := hP.lift.1.mono hWH
  unfold Seen
  have h1 : coordField W N η (chi a.k) (shift (ofV a i) (q * chi a.k)) = shift (coordField W N η (chi a.k) (ofV a i)) (q * chi a.k) := by
    have := N21_2Fin.pullAdd_shift (U := hWin) (V := W) (f := N) hMW hMj hMu (g := fun z => -chi a.k * η z) (g' := fun z => -chi a.k * η z)
      (continuousOn_const.mul hηc) (q * chi a.k) 0 (fun z _ => by simp) (ofV a i)
    rw [sub_zero] at this; exact this
  have h2 : coordField W N η (chi a.k) (ofV a i) = coordField W fP (fun z => θP z + c) (chi a.k) a.h := by
    rw [ofV_out hz hg]
    refine (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := W) (chi a.k) hd hj hu hβ hMW hMj hMu hηc (fun z hz' => ?_) (fun z hz' => ?_) a.h)
    · refine (e3 (hMu hz')).trans ?_
      show hf a.stem (localCoord (Rm a i) (N z)) = _
      rw [hR z (e0 ▸ hz'.1)]
    · show a.stem.hydroArg (localCoord (Rm a i) (N z)) + alp a i (N z) + η z = θP z + c
      rw [hη z, hR z (e0 ▸ hz'.1)]; ring
  have h3 : coordField W fP (fun z => θP z + c) (chi a.k) a.h = shift (coordField W fP θP (chi a.k) a.h) (-(c * chi a.k)) := by
    have := N21_2Fin.pullAdd_shift (U := hWin) (V := W) (f := fP) pd pj pu (g := fun z => -chi a.k * θP z) (g' := fun z => -chi a.k * (θP z + c))
      (continuousOn_const.mul pc) 0 (chi a.k * c) (fun z _ => by ring) a.h
    rw [N25_2Pin.shift_zero, zero_sub, mul_comm (chi a.k)] at this; exact this
  have h4 : restrictField W (coordField hWin fP θP (chi a.k) (shift a.h (p * chi a.k))) = coordField W fP θP (chi a.k) (shift a.h (p * chi a.k)) :=
    N21_2.restrictField_pullAdd (U := hWin) hle hP.hol hP.inj hP.up (continuousOn_const.mul hP.lift.1) _
  have h5 : coordField W fP θP (chi a.k) (shift a.h (p * chi a.k)) = shift (coordField W fP θP (chi a.k) a.h) (p * chi a.k) := by
    have := N21_2Fin.pullAdd_shift (U := hWin) (V := W) (f := fP) pd pj pu (g := fun z => -chi a.k * θP z) (g' := fun z => -chi a.k * θP z)
      (continuousOn_const.mul pc) (p * chi a.k) 0 (fun z _ => by simp) a.h
    rw [sub_zero] at this; exact this
  rw [h4, h5, h1, h2, h3, N25_2Pin.shift_shift, hpq]
  congr 1; ring

end IGBlueprint.Lib.N69_2Fin
