import IGBlueprint.Lib.N78_CcdFinAsm
import IGBlueprint.Lib.N78_LshFinEnd
import IGBlueprint.Lib.N78_1FinUqg

/-!
# Node 78.1, `SeenStep`: a path in the strip is determined by its image in the plane

`Lft I f β`: the coded path `β` of the closed strip is read as `f` by `logPoint`, at each time, and is in the open strip at a dense set of times. `Lft.shift`: two such paths over
one `f` differ by the difference of their starts, which is a whole number of turns. `Lft.zero`: no turn if both end in one receiver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_CcdFin (Pth pj Lk)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {f : ℝ → Sph} {β β' : Pth}

/-- The path `β` is read as `f`, and is in the open strip at a dense set of times. -/
structure Lft (I : AnnularCut) (f : ℝ → Sph) (β : Pth) : Prop where
  strip : ∀ t : unitInterval, max (-(β t).re) ((β t).re - I.modulus) ≤ 0
  read : ∀ t : unitInterval, I.logPoint (β t) = f t
  dense : ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 → ∃ t : ℚ, (a < t ∧ t < b) ∧ 0 < (β (pj t)).re ∧ (β (pj t)).re < I.modulus

/-- The curve of a coded path. -/
def crv (β : Pth) : Curve := Curve.ofRaw ⟨fun t => pt (β t), Piece.GACross.continuous_pt.comp β.continuous⟩

theorem crv_eq (β : Pth) : crv β = Curve.ofFun fun t => pt (β (pj t)) :=
  (N1_2.ofFun_eq_ofRaw fun u => congrArg (fun v => pt (β v)) (projIcc_val zero_le_one u).symm).symm

theorem Lft.mem (h : Lft I f β) (t : unitInterval) : (β t).re ∈ Icc 0 I.modulus := by
  have := max_le_iff.1 (h.strip t)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- `logPoint` separates the points of the open strip up to turns. -/
theorem read_inj (hI : I.marked) {z w : ℂ} (hz : z.re ∈ Ioo 0 I.modulus) (hw : w.re ∈ Ioo 0 I.modulus) (h : I.logPoint z = I.logPoint w) :
    ∃ n : ℤ, z = w + (n * fullTurn : ℝ) * Complex.I := by
  have h1 := OnePoint.coe_injective (hI.2.2.2.2.1.1.2.2.1.injOn ⟨_, N78_LshFin.ring_of hz.1 hz.2, rfl⟩ ⟨_, N78_LshFin.ring_of hw.1 hw.2, rfl⟩ h)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have : z = w + n * (2 * Real.pi * Complex.I) := by linear_combination hn
  rw [this]; unfold fullTurn; push_cast; ring

/-- **Two lifts of one path.** -/
theorem Lft.shift (hI : I.marked) (h : Lft I f β) (h' : Lft I f β') : ∃ n : ℤ, ∀ t, β t = β' t + (n * fullTurn : ℝ) * Complex.I := by
  have hT := N78_LshFin.turn_pos
  have cp : Continuous fun t : ℝ => pj t := continuous_projIcc
  have c1 : Continuous fun t : ℝ => (β (pj t)).re := Complex.continuous_re.comp (β.continuous.comp cp)
  have c2 : Continuous fun t : ℝ => (β' (pj t)).re := Complex.continuous_re.comp (β'.continuous.comp cp)
  let d : ℝ → ℂ := fun t => β (pj t) - β' (pj t)
  have cd : Continuous d := (β.continuous.comp cp).sub (β'.continuous.comp cp)
  -- the common good times
  have good : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ Ioo x y, ∃ n : ℤ, d t = (n * fullTurn : ℝ) * Complex.I := by
    intro x y hx hxy hy
    have step : ∀ {γ : Pth}, Lft I f γ → ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ Ioo x y, (γ (pj t)).re ∈ Ioo 0 I.modulus := by
      intro γ hγ x y hx hxy hy
      obtain ⟨a, a1, a2⟩ := exists_rat_btwn hxy
      obtain ⟨b, b1, b2⟩ := exists_rat_btwn a2
      obtain ⟨t, ⟨t1, t2⟩, t3⟩ := hγ.dense a b (by exact_mod_cast hx.trans a1.le) (by exact_mod_cast b1) (by exact_mod_cast b2.le.trans hy)
      exact ⟨t, ⟨a1.trans (by exact_mod_cast t1), (show (t:ℝ) < b by exact_mod_cast t2).trans b2⟩, t3⟩
    obtain ⟨t, ht, h1⟩ := step h x y hx hxy hy
    have ho : IsOpen {s : ℝ | (β (pj s)).re ∈ Ioo 0 I.modulus} := isOpen_Ioo.preimage c1
    obtain ⟨u, v, ⟨u1, u2⟩, u3⟩ := mem_nhds_iff_exists_Ioo_subset.1 (((ho.inter isOpen_Ioo).mem_nhds ⟨h1, ht⟩))
    obtain ⟨t', ht', h2⟩ := step h' (max x u) (min y v) (hx.trans (le_max_left _ _))
      (max_lt (lt_min hxy (ht.1.trans u2)) (lt_min (u1.trans ht.2) (u1.trans u2))) ((min_le_left _ _).trans hy)
    have h3 := u3 ⟨(le_max_right _ _).trans_lt ht'.1, ht'.2.trans_le (min_le_right _ _)⟩
    obtain ⟨n, hn⟩ := read_inj hI h3.1 h2 ((h.read _).trans (h'.read _).symm)
    exact ⟨t', h3.2, n, by show _ - _ = _; rw [hn]; ring⟩
  -- the difference is a number of turns at all times
  have key : ∀ t ∈ Icc (0:ℝ) 1, d t ∈ range fun n : ℤ => ((n * fullTurn : ℝ) : ℂ) * Complex.I := by
    have hcl : IsClosed (range fun n : ℤ => ((n * fullTurn : ℝ) : ℂ) * Complex.I) := by
      have e : (range fun n : ℤ => ((n * fullTurn : ℝ) : ℂ) * Complex.I) = {z : ℂ | z.re = 0} ∩ (fun z : ℂ => z.im / fullTurn) ⁻¹' range ((↑) : ℤ → ℝ) := by
        ext z
        constructor
        · rintro ⟨n, rfl⟩
          exact ⟨by simp, n, by simp [hT.ne']⟩
        · rintro ⟨h1, n, h2⟩
          refine ⟨n, Complex.ext (by simpa using h1.symm) ?_⟩
          have h2 : (n:ℝ) = z.im / fullTurn := h2
          show (((n * fullTurn : ℝ) : ℂ) * Complex.I).im = z.im
          rw [h2, div_mul_cancel₀ _ hT.ne']; simp
      rw [e]
      exact (isClosed_eq Complex.continuous_re continuous_const).inter (Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop))
    intro t ht
    have h1 : t ∈ closure {s | d s ∈ range fun n : ℤ => ((n * fullTurn : ℝ) : ℂ) * Complex.I} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨s, hs, n, hn⟩ := good (max 0 (t - ε)) (min 1 (t + ε)) (le_max_left _ _)
        (max_lt (lt_min one_pos (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))) (min_le_left _ _)
      refine ⟨s, ⟨n, hn.symm⟩, ?_⟩
      have h1 := (max_lt_iff.1 hs.1).2
      have h2 := (lt_min_iff.1 hs.2).2
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    exact (hcl.preimage cd).closure_eq.subset h1
  choose! m hm using key
  -- the number is constant
  have cst : ∀ t ∈ Icc (0:ℝ) 1, m t = m 0 := by
    intro t ht
    by_contra hne
    let g : ℝ → ℝ := fun s => (d s).im / fullTurn
    have hg : ContinuousOn g (Icc 0 t) := (by fun_prop : Continuous g).continuousOn
    have gv : ∀ s ∈ Icc (0:ℝ) 1, g s = m s := fun s hs => by
      show (d s).im / fullTurn = _
      rw [← hm s hs]; simp [hT.ne']
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hs : ∃ s ∈ Icc 0 t, ∃ k : ℤ, g s = k + 1/2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨s, hs, e⟩ := intermediate_value_Icc' ht.1 hg (show (m t : ℝ) + 1/2 ∈ Icc (g t) (g 0) by
          rw [gv t ht, gv 0 h0]; have : (m t : ℝ) + 1 ≤ m 0 := by exact_mod_cast h
          exact ⟨by linarith, by linarith⟩)
        exact ⟨s, hs, _, e⟩
      · obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht.1 hg (show (m 0 : ℝ) + 1/2 ∈ Icc (g 0) (g t) by
          rw [gv t ht, gv 0 h0]; have : (m 0 : ℝ) + 1 ≤ m t := by exact_mod_cast h
          exact ⟨by linarith, by linarith⟩)
        exact ⟨s, hs, _, e⟩
    obtain ⟨s, hs, k, e⟩ := hs
    rw [gv s ⟨hs.1, hs.2.trans ht.2⟩] at e
    have e2 : ((2 * m s : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective e2
    omega
  refine ⟨m 0, fun t => ?_⟩
  have h1 := hm t t.2
  rw [cst t t.2] at h1
  have h2 : d t = β t - β' t := by show β (pj t) - β' (pj t) = _; rw [show pj t = t from projIcc_val _ _]
  have h1 : ((m 0 * fullTurn : ℝ) : ℂ) * Complex.I = β t - β' t := h1.trans h2
  rw [h1]; ring

theorem crv_congr (h : ∀ t, β t = β' t) : crv β = crv β' := by rw [ContinuousMap.ext h]

/-- One start, one lift. -/
theorem Lft.same (hI : I.marked) (h : Lft I f β) (h' : Lft I f β') (h0 : β 0 = β' 0) : β = β' := by
  obtain ⟨n, hn⟩ := h.shift hI h'
  have h1 := hn 0
  rw [h0] at h1
  exact ContinuousMap.ext fun t => by rw [hn t, (left_eq_add.1 h1), add_zero]

/-- **No turn between two ends in one receiver.** -/
theorem no_turn (hI : I.marked) {s : Bool} {y : ℝ} {k : ℤ} (h1 : I.edgeAngle y - fullTurn * I.outer.offsets s ∈ I.outer.receivers s)
    (h2 : I.edgeAngle (y + fullTurn * k) - fullTurn * I.outer.offsets s ∈ I.outer.receivers s) : k = 0 := by
  rw [edgeTurn I hI] at h2
  have short := receiver_short hI.1 s
  have hp := N78_LshFin.turn_pos
  have b1 : fullTurn * (k : ℝ) < fullTurn * 1 := by linarith [h1.1, h1.2, h2.1, h2.2, short]
  have b2 : fullTurn * (-1) < fullTurn * (k : ℝ) := by linarith [h1.1, h1.2, h2.1, h2.2, short]
  have k1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_left b1 hp.le
  have k2 : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_left b2 hp.le
  have k3 : k < 1 := by exact_mod_cast k1
  have k4 : -1 < k := by exact_mod_cast k2
  omega

end IGBlueprint.Lib.N78_Mzq
end
