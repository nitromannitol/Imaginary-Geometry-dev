import IGBlueprint.Lib.N72_4FinCtc
import IGBlueprint.Lib.N72_4FinHgt
import IGBlueprint.Lib.N62_8FinBkGate
import IGBlueprint.Lib.N29_12FinLoc
import IGBlueprint.Lib.N30_4FinOwLB

/-!
# Node 72.4, `SeenStep`: the constant

`match_const`: if the field agrees with that of the gate pair up to a constant, and its boundary value at the contact is `lam - height` up to turns, then the
constant is a multiple of the period of the angle, and it goes into the lift of the argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts)
open IGBlueprint.Lib.N27_5Fin (GoodLine)
open IGBlueprint.Lib.N62_8Fin (SideChart Banked BankGates base bankHeight)

theorem arg_int {x y : ℝ} {z : ℂ} (h : ArgOf x z) (h' : ArgOf y z) : ∃ n : ℤ, x = y + 2 * π * n := by
  have h0 : (‖z‖ : ℂ) ≠ 0 := by simpa using h.1
  have h1 : cis x = cis y := mul_left_cancel₀ h0 (h.2.symm.trans h'.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have h2 : (x : ℂ) = y + 2 * π * n := mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hn)
  exact_mod_cast h2

/-- The bank height on the right side, up to turns. -/
theorem bank_mod {k : ℝ} {c : Passage} {u r x y : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ} (h : SideChart c .right u r Φ L α ρ)
    (hx : x ∈ Ioo (-r) r) (hy : y ∈ Ioo (-r) r) (hxy : x < y) (hc : ArgOf (c.arg (ρ y) (ρ x)) (c.pos (ρ x) - c.pos (ρ y))) :
    ∃ n : ℤ, bankHeight k c .right L ρ x y = lam k + c.offset + 2 * π * chi k * n := by
  have hlt : ρ y < ρ x := by
    have := h.mono hx hy hxy
    simpa [Side.opp, Side.sign] using this
  have hb : ∀ {t : ℝ}, t ∈ Ioo (-r) r → (t : ℂ) ∈ base r := fun {t} ht => ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht⟩
  have h1 := (h.pair.2 _ (hb hx) _ (hb hy) (by exact_mod_cast hxy.ne)).1
  have hp : (0 : ℝ) < y - x := sub_pos.2 hxy
  have h2 : ArgOf (L x y + π) (c.pos (ρ x) - c.pos (ρ y)) := by
    rw [← (h.mem x hx).2, ← (h.mem y hy).2]
    have e : Φ x - Φ y = (((y - x : ℝ)) : ℂ) * (-((Φ y - Φ x) / ((y : ℂ) - x))) := by
      have : ((y : ℂ) - x) ≠ 0 := by rw [← Complex.ofReal_sub]; exact_mod_cast hp.ne'
      push_cast; field_simp; ring
    have hn : (Φ y - Φ x) / ((y : ℂ) - x) ≠ 0 := h1.1
    refine ⟨by rw [e]; exact mul_ne_zero (by exact_mod_cast hp.ne') (neg_ne_zero.2 hn), ?_⟩
    rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    nth_rw 1 [h1.2]
    have : cis (L x y + π) = -cis (L x y) := by
      unfold cis; rw [show ((L x y + π : ℝ) : ℂ) * Complex.I = L x y * Complex.I + π * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [this]; push_cast; ring
  obtain ⟨n, hn⟩ := arg_int hc h2
  refine ⟨n, ?_⟩
  unfold bankHeight
  rw [min_eq_right hlt.le, max_eq_left hlt.le, hn]
  show (1 : ℝ) * _ + _ + _ * (_ - _ - π) = _
  ring

theorem hb_eq (x r : ℝ) : hb x r = HB x r := by unfold hb HB N53_3Fin.Rd.hb; rw [inter_comm]

theorem mem_hb {x r : ℝ} {z : ℂ} : z ∈ points (hb x r) ↔ 0 < z.im ∧ ‖z - x‖ < r := by
  rw [hb_eq, HB_pts]
  show z ∈ ball (x : ℂ) r ∧ 0 < z.im ↔ _
  rw [mem_ball, dist_eq_norm, and_comm]

theorem hb_sub {x r : ℝ} : points (hb x r) ⊆ hbc x r := fun _ hz => ⟨(mem_hb.1 hz).1.le, (mem_hb.1 hz).2⟩

variable {k x r : ℝ} {g : GatePair} {G : HField} {A : Curve} {t : ℝ} {φ : ℂ → ℂ} {α : ℂ → ℝ} {u v : ℝ} {ρ τ : ℝ → ℝ}

/-- The real line at a contact, as a side chart of the first line. -/
theorem Match.side {f : Fld (hb x r)} (h : Match k g G x r f A t φ α u v ρ τ) (hl : GoodLine (g.first k G) g.x) :
    ∃ L, SideChart (g.first k G) .right u (r/2) (fun z => φ (x + z)) L (fun z => α (x + z)) (fun y => ρ (x + y)) := by
  have hr := h.pos
  have hr0 : 0 < r / 2 := by positivity
  have hcl : ∀ z ∈ closure (halfDisk (r/2)), (x : ℂ) + z ∈ hbc x r := fun z hz => by
    obtain ⟨h1, h2⟩ := N27_6Fin.clHalf_sub hz
    refine ⟨by simpa using h1, ?_⟩
    rw [add_sub_cancel_left]; linarith
  have hop : ∀ z ∈ halfDisk (r/2), (x : ℂ) + z ∈ points (hb x r) := fun z hz => by
    refine mem_hb.2 ⟨by have : 0 < z.im := hz.1; simpa using this, ?_⟩
    have := mem_ball_zero_iff.1 hz.2
    rw [add_sub_cancel_left]; linarith
  have hre : ∀ y ∈ Ioo (-(r/2)) (r/2), x + y ∈ Ioo (x - r) (x + r) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have c1 : ContinuousOn (fun z => φ (x + z)) (closure (halfDisk (r/2))) := h.cont.comp (by fun_prop) hcl
  have c2 : InjOn (fun z => φ (x + z)) (closure (halfDisk (r/2))) := fun z hz w hw e => add_left_cancel (h.inj (hcl z hz) (hcl w hw) e)
  have c3 : DifferentiableOn ℂ (fun z => φ (x + z)) (halfDisk (r/2)) := h.diff.comp (by fun_prop) hop
  have c4 : Lift (halfDisk (r/2)) (fun z => φ (x + z)) (fun z => α (x + z)) := by
    refine ⟨h.lift.1.comp (by fun_prop) hop, fun z hz => ?_⟩
    rw [deriv_comp_const_add]; exact h.lift.2 _ (hop z hz)
  obtain ⟨L, l1, l2⟩ := N62_8Fin.exists_lift hr0 c1 c2 c3 c4
  have hBc : base (r/2) ⊆ closure (halfDisk (r/2)) := N62_8Fin.base_sub_closure
  obtain ⟨b1, b2, b3, b4⟩ := h.bank
  refine ⟨L, hr0, c1.mono hBc, c2.mono hBc, c3, N27_3Fin.pairLift_mono l1 hBc, l2, by rw [add_zero, b1], b2.comp (by fun_prop) hre,
    fun y hy z hz hyz => ?_, fun y hy => ?_⟩
  · have := b3 (hre y hy) (hre z hz) (by linarith)
    show (-1 : ℝ) * ρ (x + y) < -1 * ρ (x + z); linarith
  · have h1 := b4 _ (hre y hy)
    refine ⟨by rw [hl.I]; exact h1.1, ?_⟩
    rw [← h1.2]; push_cast; rfl

/-- **The height of the bank**, up to turns. -/
theorem Match.bv {f : Fld (hb x r)} (h : Match k g G x r f A t φ α u v ρ τ) (hl : GoodLine (g.first k G) g.x) (hG : G ∈ BankGates k g) :
    ∃ n : ℤ, RdAt G φ (fun z => -chi k * α z) x (lam k - g.α * chi k + 2 * π * chi k * n) := by
  obtain ⟨L, S⟩ := h.side hl
  have hgu := h.con.1
  have hr := h.pos
  obtain ⟨r', hr', hv⟩ := hG.1 u hgu _ _ _ _ _ _ S fun z hz => h.maps ⟨by
    have : 0 < z.im := hz.1
    simpa using this.le, by have := mem_ball_zero_iff.1 hz.2; rw [add_sub_cancel_left]; linarith⟩
  -- two points near the contact
  obtain ⟨d, hd, -, -, -, hA⟩ := hl.localArc ⟨hgu.1, hgu.2.1⟩
  have hc0 : ContinuousAt (fun y => ρ (x + y)) 0 := S.time.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), ρ (x + y) ∈ Ioo (u - d) (u + d) ∧ y ∈ Ioo 0 r' := by
    refine Filter.Eventually.and ?_ (Ioo_mem_nhdsGT hr'.1)
    refine (hc0.eventually ?_).filter_mono nhdsWithin_le_nhds
    have e0 : ρ (x + 0) = u := S.at_
    show Ioo (u - d) (u + d) ∈ 𝓝 (ρ (x + 0))
    rw [e0]; exact Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨y, hy, hy'⟩ := hev.exists
  have m0 : (0 : ℝ) ∈ Ioo (-r') r' := ⟨by linarith [hr'.1], hr'.1⟩
  have m1 : y ∈ Ioo (-r') r' := ⟨by linarith [hr'.1, hy'.1], hy'.2⟩
  have mR : ∀ {q : ℝ}, q ∈ Ioo (-r') r' → q ∈ Ioo (-(r/2)) (r/2) := fun {q} hq => ⟨by linarith [hq.1, hr'.2], by linarith [hq.2, hr'.2]⟩
  have hlt : ρ (x + y) < ρ (x + 0) := by
    have := S.mono (mR m0) (mR m1) hy'.1
    simpa [Side.opp, Side.sign] using this
  obtain ⟨n, hn⟩ := bank_mod (k := k) S (mR m0) (mR m1) hy'.1 (by
    have e0 : ρ (x + 0) = u := S.at_
    refine hA.2 (ρ (x + y), ρ (x + 0)) ?_
    rw [e0]; rw [e0] at hlt
    exact ⟨⟨hy.1.le, hy.2.le⟩, ⟨by linarith, by linarith⟩, hlt⟩)
  have hbv := hv 0 m0 y m1 hy'.1
  rw [hn] at hbv
  refine ⟨n, ?_⟩
  have hop : ∀ z ∈ halfDisk r', (x : ℂ) + z ∈ points (hb x r) := fun z hz => by
    refine mem_hb.2 ⟨by have : 0 < z.im := hz.1; simpa using this, ?_⟩
    have := mem_ball_zero_iff.1 hz.2
    rw [add_sub_cancel_left]; linarith [hr'.2]
  have hb0 : ∀ q, N53_3Fin.Rd.hb 0 q = halfDisk q := fun q => by rw [N53_3Fin.Rd.hb, halfDisk, inter_comm, Complex.ofReal_zero]
  have hw : HB 0 r' = hCap r' := by unfold HB hCap; rw [hb0]
  have hR : RdAt G (fun z => φ (x + z)) (fun z => -chi k * α (x + z)) 0 (lam k - g.α * chi k + 2 * π * chi k * n) := by
    refine ⟨r', hr'.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb0]; exact h.diff.comp (by fun_prop) hop
    · rw [hb0]; exact fun z hz w hw e => add_left_cancel (h.inj (hb_sub (hop z hz)) (hb_sub (hop w hw)) e)
    · rw [hb0]; exact fun z hz => h.maps (hb_sub (hop z hz))
    · rw [hb0]; exact continuousOn_const.mul (h.lift.1.comp (by fun_prop) hop)
    · rw [hw, zero_sub, zero_add]
      have e : lam k - g.α * chi k + 2 * π * chi k * n = lam k + (g.first k G).offset + 2 * π * chi k * n := by
        show _ = lam k + -g.α * chi k + _; ring
      rw [e]; exact hbv
  have hgm := hR.germ (x := x) (κ := fun z => z - x) (R := 1) (γ := fun _ => 0) (c := 0) one_pos ⟨by fun_prop, fun x _ => by simp⟩
    (fun z hz => by have : 0 < z.im := hz.2; simpa using this) (fun z _ hz => by simpa using hz) (by simp) (by simp) continuousOn_const (fun _ _ => rfl)
  rw [add_zero] at hgm
  refine hgm.congr one_pos (fun z _ => ?_) fun z _ => ?_
  · show φ z = φ (x + (z - x)); rw [add_sub_cancel]
  · show -chi k * α z = -chi k * α (x + (z - x)) + 0
    rw [add_sub_cancel, add_zero]

/-- **The constant goes into the argument.** -/
theorem Match.const {f : Fld (hb x r)} {c ε₀ : ℝ} {m : ℤ} (h : Match k g G x r (shift f c) A t φ α u v ρ τ) (hl : GoodLine (g.first k G) g.x)
    (hG : G ∈ BankGates k g) (hε : 0 < ε₀) (hle : HB x ε₀ ≤ hb x r)
    (hv : boundaryValue (restrictField (HB x ε₀) f) (Ioo (x - ε₀) (x + ε₀)) (lam k - g.height k + 2 * π * chi k * m)) :
    ∃ α', Match k g G x r f A t φ α' u v ρ τ := by
  obtain ⟨n, hn⟩ := h.bv hl hG
  have hi : InjOn φ (points (hb x r)) := h.inj.mono hb_sub
  have hm : MapsTo φ (points (hb x r)) (points hWin) := fun z hz => h.maps (hb_sub hz)
  have hc : ContinuousOn (fun z => -chi k * α z) (points (hb x r)) := continuousOn_const.mul h.lift.1
  have hf : shift f c = shift (pullAdd (hb x r) φ (fun z => -chi k * α z) G) (g.β * chi k) := by
    rw [h.field]; exact N21_2.pullAdd_shift_window h.diff hi hm hc G _
  have hf' : f = shift (pullAdd (hb x r) φ (fun z => -chi k * α z) G) (g.β * chi k - c) := by
    have := congrArg (fun q => shift q (-c)) hf
    simp only [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero] at this
    rw [this, sub_eq_add_neg]
  -- the constant
  obtain ⟨δ, hδ, -, -, -, -, a5⟩ := hn.small hε
  have hle2 : HB x δ ≤ HB x ε₀ := N53_3Fin.Rd.HB_le (N53_3Fin.Rd.hb_mono hδ.2)
  have b1 := N62_8Fin.bv_restrict hle2 (HB_pts x δ) hv (I := Ioo (x - δ) (x + δ)) (fun y hy => ⟨by linarith [hy.1, hδ.2], by linarith [hy.2, hδ.2]⟩) fun y hy => hy
  rw [N30_4FinOwL.restrict_restrict hle2 hle, hf', N29_12Fin.restrict_shift (hle2.trans hle),
    N53_3Fin.Rd.restr (hle2.trans hle) h.diff hi hm hc] at b1
  have hδ0 := hδ.1
  have e1 := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨x, by constructor <;> linarith⟩ (N62_8Fin.bv_shift (c := g.β * chi k - c) a5) b1
  have e2 : c = 2 * π * chi k * ((n - m : ℤ) : ℝ) := by
    unfold GatePair.height at e1; push_cast; linear_combination -e1
  refine ⟨fun z => α z + ((n - m : ℤ) : ℝ) * fullTurn, h.pos, h.cont, h.inj, h.diff, h.maps, ⟨h.lift.1.add continuousOn_const, fun z hz =>
    (N29_1.argOf_add_int_mul _).2 (h.lift.2 z hz)⟩, ?_, h.con, h.at_, h.bank, h.time, h.wall⟩
  nth_rw 1 [hf']
  symm
  refine (N21_2Fin.pullAdd_shift h.diff hi hm (g := fun z => -chi k * α z) hc _ (2 * π * chi k * ((n - m : ℤ) : ℝ)) (fun z _ => ?_) G).trans ?_
  · show -chi k * (α z + ((n - m : ℤ) : ℝ) * fullTurn) = -chi k * α z - _
    unfold fullTurn; ring
  · rw [← e2]

end IGBlueprint.Lib.N72_4Fin
